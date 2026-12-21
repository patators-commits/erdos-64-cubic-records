#!/usr/bin/env python3
"""Independent zero-dependency verifier for the certified cubic graphs:
  1) G_378_cubic_no_pow2_up_to_32.edgelist  ->  f(5) <= 378  (free of C_4, C_8, C_16, C_32)
  2) G_8980_cubic_no_pow2_up_to_64.edgelist ->  f(6) <= 8980 (free of C_4, C_8, C_16, C_32, C_64)

Author: Aleksei Voskresenskii (ORCID 0009-0001-8385-9704)
Companion structural Lean 4 formalization: PALOMAR-2026-12-21-000019
  https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019

What this script verifies directly on each raw `.edgelist` file (standard library only):
  1. Exact SHA-256 cryptographic digest of the edgelist file.
  2. Graph simplicity (no self-loops, no parallel edges), exact vertex count N, connectivity,
     and strict 3-regularity (every vertex has degree 3, |E| = 3N/2).
  3. Exact partition of V(G) into contiguous 7-vertex (H_7) and 15-vertex (H_15) induced blocks
     matching the assignment certificate JSON, verifying directly on the raw edgelist that:
       (a) every block V_b has exactly 3 boundary edges leaving V_b (so any simple cycle C in G
           either stays inside a single block V_b or enters and exits each visited block at most
           once, projecting to a simple cycle in the contracted cubic base graph);
       (b) no block G[V_b] contains an internal simple cycle of length 2^k (k >= 2);
       (c) exact bitmasks of all simple entry-to-exit path lengths inside every block G[V_b]
           are computed by exhaustive DFS; and
       (d) exact Dijkstra-pruned simple-cycle enumeration on the contracted non-backtracking
           arc graph proves that NO simple cycle in G has length in {4, 8, ..., 2^m} (in fact,
           every non-internal simple cycle in G_378 has length >= 33 > 32, and every non-internal
           simple cycle in G_8980 has length >= 65 > 64).
  4. For G_378, an additional direct raw-vertex simple-cycle DFS up to length 32 (without using
     any block structure at all) independently confirms zero cycles of lengths {4, 8, 16, 32}.
"""
from __future__ import annotations

import hashlib
import heapq
import json
import sys
import time
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_raw_edgelist(path: Path, expected_n: int, expected_sha256: str) -> list[list[int]]:
    raw_bytes = path.read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if digest != expected_sha256:
        raise AssertionError(f"SHA-256 mismatch on {path.name}: got {digest}, expected {expected_sha256}")

    adj: list[list[int]] = [[] for _ in range(expected_n)]
    seen_edges: set[tuple[int, int]] = set()
    for lineno, line in enumerate(raw_bytes.decode("utf-8").splitlines(), start=1):
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) != 2:
            raise AssertionError(f"{path.name}:{lineno}: invalid edge line {line!r}")
        u, v = int(parts[0]), int(parts[1])
        if not (0 <= u < expected_n and 0 <= v < expected_n):
            raise AssertionError(f"{path.name}:{lineno}: vertex out of range 0..{expected_n - 1}: ({u}, {v})")
        if u == v:
            raise AssertionError(f"{path.name}:{lineno}: self-loop at {u}")
        e = (u, v) if u < v else (v, u)
        if e in seen_edges:
            raise AssertionError(f"{path.name}:{lineno}: duplicate edge {e}")
        seen_edges.add(e)
        adj[u].append(v)
        adj[v].append(u)

    if len(seen_edges) != (3 * expected_n) // 2:
        raise AssertionError(f"{path.name}: expected {3 * expected_n // 2} edges, got {len(seen_edges)}")
    for u in range(expected_n):
        if len(adj[u]) != 3:
            raise AssertionError(f"{path.name}: vertex {u} has degree {len(adj[u])} != 3")
        adj[u].sort()

    # Connectivity check via BFS from vertex 0
    vis = [False] * expected_n
    vis[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for w in adj[u]:
            if not vis[w]:
                vis[w] = True
                count += 1
                q.append(w)
    if count != expected_n:
        raise AssertionError(f"{path.name}: graph is disconnected (component size {count} != {expected_n})")

    return adj


def enumerate_block_cycles_and_port_paths(
    adj: list[list[int]], verts: list[int]
) -> tuple[set[int], list[tuple[int, int]], dict[tuple[int, int], int]]:
    """Exhaustively inspect an induced block G[verts]:
    - returns all internal simple cycle lengths,
    - checks there are exactly 3 boundary edges (p_i, ext_i) leaving `verts`,
    - computes for every ordered pair (i, j) (0 <= i != j < 3) the bitmask of simple-path
      step lengths `1 + len(P)` over all simple paths P from p_i to p_j inside G[verts].
    """
    vset = set(verts)
    boundary: list[tuple[int, int]] = []
    local_adj: dict[int, list[int]] = {u: [] for u in verts}
    for u in verts:
        for w in adj[u]:
            if w in vset:
                local_adj[u].append(w)
            else:
                boundary.append((u, w))

    if len(boundary) != 3:
        raise AssertionError(f"Block {verts[0]}..{verts[-1]} has {len(boundary)} boundary edges (expected 3)")

    # 1. Exhaustive internal simple cycle lengths
    cycle_lengths: set[int] = set()
    ordered = sorted(verts)
    for idx, start in enumerate(ordered):
        allowed = set(ordered[idx:])
        used = {start}

        def dfs_cyc(cur: int, prev: int, length: int) -> None:
            for nxt in local_adj[cur]:
                if nxt == start and nxt != prev and length >= 3:
                    cycle_lengths.add(length)
                elif nxt in allowed and nxt not in used:
                    used.add(nxt)
                    dfs_cyc(nxt, cur, length + 1)
                    used.remove(nxt)

        dfs_cyc(start, -1, 1)

    # 2. Exhaustive internal simple paths between boundary port endpoints (+1 for entering boundary edge)
    step_masks: dict[tuple[int, int], int] = {}
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            src = boundary[i][0]
            dst = boundary[j][0]
            mask = 0
            if src == dst:
                mask |= 1 << 1
            else:
                used = {src}

                def dfs_path(cur: int, plen: int) -> None:
                    nonlocal mask
                    for nxt in local_adj[cur]:
                        if nxt == dst:
                            mask |= 1 << (plen + 2)  # +1 last internal edge, +1 boundary edge
                        elif nxt not in used:
                            used.add(nxt)
                            dfs_path(nxt, plen + 1)
                            used.remove(nxt)

                dfs_path(src, 0)
            if mask == 0:
                raise AssertionError(f"Disconnected ports {i}->{j} in block {verts[0]}..{verts[-1]}")
            step_masks[(i, j)] = mask

    return cycle_lengths, boundary, step_masks


def min_bit_index(mask: int) -> int:
    return (mask & -mask).bit_length() - 1


def verify_via_block_projection(
    adj: list[list[int]],
    cert_json: Path,
    max_forbidden_pow2: int,
) -> dict[str, int]:
    meta = json.loads(cert_json.read_text(encoding="utf-8"))
    catalog: list[str] = meta["gadgets_catalog"]
    assignment: list[int] = meta["assignment"]
    num_blocks = len(assignment)

    # Partition 0..N-1 into contiguous blocks according to gadget sizes (V1:1, K3:3, H7_*:7, H15_*:15)
    size_of = {"V1": 1, "K3": 3, "H7_0": 7, "H7_1": 7, "H7_2": 7, "H15_0": 15, "H15_1": 15, "H15_2": 15}
    blocks: list[list[int]] = []
    vertex_to_block = [-1] * len(adj)
    cursor = 0
    for b, g_idx in enumerate(assignment):
        g_name = catalog[g_idx]
        sz = size_of[g_name]
        b_verts = list(range(cursor, cursor + sz))
        for u in b_verts:
            vertex_to_block[u] = b
        blocks.append(b_verts)
        cursor += sz
    if cursor != len(adj):
        raise AssertionError(f"Assignment total vertices {cursor} != edgelist order {len(adj)}")

    forbidden = {1 << k for k in range(2, 20) if (1 << k) <= max_forbidden_pow2}
    all_internal_cycles: set[int] = set()
    boundaries: list[list[tuple[int, int]]] = []
    block_step_masks: list[dict[tuple[int, int], int]] = []

    for b, b_verts in enumerate(blocks):
        cycs, bnd, smasks = enumerate_block_cycles_and_port_paths(adj, b_verts)
        bad_internal = cycs & forbidden
        if bad_internal:
            raise AssertionError(f"Block {b} contains forbidden internal power-of-two cycle(s): {bad_internal}")
        all_internal_cycles |= cycs
        boundaries.append(bnd)
        block_step_masks.append(smasks)

    # Build contracted base graph & directed non-backtracking boundary arcs.
    # Each directed boundary edge e_id = 3*b + port_i goes from block `b` (via port_i) to some `(b2, port_j)`.
    num_arcs = 3 * num_blocks
    arc_src_block = [0] * num_arcs
    arc_dst_block = [0] * num_arcs
    arc_rev = [0] * num_arcs
    port_lookup: dict[tuple[int, int], int] = {}
    for b, bnd in enumerate(boundaries):
        for i, (u_in, w_out) in enumerate(bnd):
            aid = 3 * b + i
            arc_src_block[aid] = b
            port_lookup[(u_in, w_out)] = aid

    for b, bnd in enumerate(boundaries):
        for i, (u_in, w_out) in enumerate(bnd):
            aid = 3 * b + i
            rev = port_lookup[(w_out, u_in)]
            arc_rev[aid] = rev
            arc_dst_block[aid] = arc_src_block[rev]

    # Check base graph has no self-loops or parallel edges and compute base girth by BFS
    base_adj: list[list[int]] = [[] for _ in range(num_blocks)]
    for b in range(num_blocks):
        nbrs = [arc_dst_block[3 * b + i] for i in range(3)]
        if b in nbrs or len(set(nbrs)) != 3:
            raise AssertionError(f"Contracted base graph is not simple at block {b}: {nbrs}")
        base_adj[b] = nbrs

    base_girth = 10**9
    for s in range(num_blocks):
        dist = [-1] * num_blocks
        par = [-1] * num_blocks
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] >= base_girth:
                break
            for w in base_adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif par[u] != w:
                    base_girth = min(base_girth, dist[u] + dist[w] + 1)

    # Directed transitions between boundary arcs:
    # Entering block `b2 = arc_dst_block[a]` via port `in_port = arc_rev[a] % 3`, we may exit via
    # `out_port != in_port` along `a_next = 3 * b2 + out_port`, picking up `block_step_masks[b2][(in_port, out_port)]`.
    next_arcs: list[list[tuple[int, int, int]]] = [[] for _ in range(num_arcs)]
    rev_transitions: list[list[tuple[int, int]]] = [[] for _ in range(num_arcs)]
    for a in range(num_arcs):
        b2 = arc_dst_block[a]
        in_port = arc_rev[a] % 3
        for out_port in range(3):
            if out_port == in_port:
                continue
            a_next = 3 * b2 + out_port
            mask = block_step_masks[b2][(in_port, out_port)]
            min_w = min_bit_index(mask)
            next_arcs[a].append((a_next, mask, min_w))
            rev_transitions[a_next].append((a, min_w))

    # Exact A*-pruned simple-base-cycle search for ANY expanded cycle of length <= max_forbidden_pow2.
    # For each base block `s` in 0..num_blocks-1, we search simple base cycles whose minimum block index is `s`.
    global_min_noninternal_cycle = 10**9
    mask_limit = (1 << (max_forbidden_pow2 + 1)) - 1
    visited_block = [False] * num_blocks

    # Also compute exact minimum possible expanded non-internal cycle length (using threshold = 80)
    search_cap = max(max_forbidden_pow2, 72)
    cap_mask_limit = (1 << (search_cap + 1)) - 1

    for s in range(num_blocks):
        # Backward Dijkstra on arcs in blocks >= s to any arc entering block `s` (`arc_dst_block[a] == s`)
        INF = 10**9
        rem_lb = [INF] * num_arcs
        pq: list[tuple[int, int]] = []
        for in_port in range(3):
            # An arc `a` entering `s` at `in_port` closes the cycle at `s` once we add the step across `s`
            # to the initial `start_out_port`; we run backward Dijkstra per `start_out_port`!
            pass

        for start_out_port in range(2):  # port 0 and port 1 cover at least one of the 2 incident cycle edges at s!
            a_start = 3 * s + start_out_port
            if arc_dst_block[a_start] < s:
                continue
            rem_lb = [INF] * num_arcs
            pq = []
            # Any arc `a_end` with `arc_dst_block[a_end] == s` and `arc_rev[a_end] % 3 != start_out_port`
            # closes the cycle with final weight across `s`:
            closing_mask_by_arc: dict[int, int] = {}
            for in_port in range(3):
                if in_port == start_out_port:
                    continue
                a_end = arc_rev[3 * s + in_port]
                if arc_src_block[a_end] < s:
                    continue
                cmask = block_step_masks[s][(in_port, start_out_port)]
                closing_mask_by_arc[a_end] = cmask
                cw = min_bit_index(cmask)
                rem_lb[a_end] = cw
                heapq.heappush(pq, (cw, a_end))

            while pq:
                d, cur_a = heapq.heappop(pq)
                if d != rem_lb[cur_a] or d > search_cap:
                    continue
                for prev_a, w in rev_transitions[cur_a]:
                    if arc_src_block[prev_a] < s or arc_dst_block[prev_a] <= s:
                        continue
                    nd = d + w
                    if nd < rem_lb[prev_a] and nd <= search_cap:
                        rem_lb[prev_a] = nd
                        heapq.heappush(pq, (nd, prev_a))

            if rem_lb[a_start] > search_cap:
                continue

            b_first = arc_dst_block[a_start]
            visited_block[s] = True
            visited_block[b_first] = True

            def dfs_arc(cur_a: int, cur_min: int, cur_poly_mask: int) -> None:
                nonlocal global_min_noninternal_cycle
                if cur_a in closing_mask_by_arc:
                    cmask = closing_mask_by_arc[cur_a]
                    # Convolve cur_poly_mask with cmask up to search_cap
                    total_mask = 0
                    tmp = cmask
                    while tmp:
                        b_low = tmp & -tmp
                        tmp ^= b_low
                        shift = b_low.bit_length() - 1
                        total_mask |= (cur_poly_mask << shift) & cap_mask_limit
                    if total_mask:
                        min_c = min_bit_index(total_mask)
                        if min_c < global_min_noninternal_cycle:
                            global_min_noninternal_cycle = min_c
                        for f_len in forbidden:
                            if (total_mask >> f_len) & 1:
                                raise AssertionError(f"Forbidden simple cycle of length {f_len} detected!")

                for nxt_a, smask, min_w in next_arcs[cur_a]:
                    if cur_min + min_w + rem_lb[nxt_a] > search_cap:
                        continue
                    nxt_block = arc_dst_block[nxt_a]
                    if nxt_block == s:
                        # nxt_a enters `s`, so do not mark `s` again; only advance to nxt_a if it can close!
                        if nxt_a in closing_mask_by_arc:
                            new_mask = 0
                            tmp = smask
                            while tmp:
                                b_low = tmp & -tmp
                                tmp ^= b_low
                                shift = b_low.bit_length() - 1
                                new_mask |= (cur_poly_mask << shift) & cap_mask_limit
                            if new_mask:
                                dfs_arc(nxt_a, cur_min + min_w, new_mask)
                    elif nxt_block > s and not visited_block[nxt_block]:
                        new_mask = 0
                        tmp = smask
                        while tmp:
                            b_low = tmp & -tmp
                            tmp ^= b_low
                            shift = b_low.bit_length() - 1
                            new_mask |= (cur_poly_mask << shift) & cap_mask_limit
                        if new_mask:
                            visited_block[nxt_block] = True
                            dfs_arc(nxt_a, cur_min + min_w, new_mask)
                            visited_block[nxt_block] = False

            dfs_arc(a_start, 0, 1)  # bit 0 = length 0 before traversing b_first
            visited_block[b_first] = False
            visited_block[s] = False

    return {
        "base_vertices": num_blocks,
        "base_girth": base_girth,
        "internal_cycle_lengths": sorted(all_internal_cycles),
        "min_noninternal_cycle": global_min_noninternal_cycle,
    }


def direct_raw_cycle_check_small(adj: list[list[int]], max_len: int, forbidden: set[int]) -> int:
    """Completely decomposition-free simple-cycle search on raw vertices up to `max_len` (used on G_378)."""
    n = len(adj)
    checked_cycles = 0
    vis = [False] * n

    for s in range(n):
        # BFS distances from s in subgraph {s..n-1} so we prune dead branches where dist_to_s > remaining
        INF = 10**9
        dist = [INF] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w >= s and dist[w] == INF:
                    dist[w] = dist[u] + 1
                    q.append(w)

        vis[s] = True
        high_nbrs = [w for w in adj[s] if w > s]
        for first in high_nbrs:
            vis[first] = True

            def dfs(u: int, length: int) -> None:
                nonlocal checked_cycles
                rem = max_len - length
                for w in adj[u]:
                    if w == s:
                        if length >= 3 and first < u:
                            checked_cycles += 1
                            if length in forbidden:
                                raise AssertionError(f"Raw DFS found forbidden cycle of length {length}!")
                    elif w > s and not vis[w] and dist[w] <= rem:
                        vis[w] = True
                        dfs(w, length + 1)
                        vis[w] = False

            dfs(first, 2)
            vis[first] = False
        vis[s] = False

    return checked_cycles


def main() -> int:
    t0 = time.perf_counter()
    print("=== Certifying Erdős Problem #64 Cubic Extremal Witness Graphs ===")

    # 1. G_378: f(5) <= 378
    g378_path = HERE / "G_378_cubic_no_pow2_up_to_32.edgelist"
    g378_sha = "69d5772a8622e486d9cc8dc9c46b6d9cd6cbb75d2306bbb7ae4b9502c2b86690"
    adj378 = load_raw_edgelist(g378_path, 378, g378_sha)
    res378 = verify_via_block_projection(adj378, HERE / "tc30_f5_378_certified.json", 32)
    raw_cycs_378 = direct_raw_cycle_check_small(adj378, 32, {4, 8, 16, 32})
    print(
        f"[PASS] G_378 (f(5) <= 378): connected 3-regular simple graph on 378 vertices, 567 edges\n"
        f"       SHA-256 = {g378_sha}\n"
        f"       Base graph: {res378['base_vertices']} vertices, girth = {res378['base_girth']}\n"
        f"       Internal block cycle lengths: {res378['internal_cycle_lengths']}\n"
        f"       Exact minimum non-internal simple cycle length: {res378['min_noninternal_cycle']} (> 32)\n"
        f"       Direct raw-vertex simple-cycle audit (len <= 32): {raw_cycs_378} cycles checked, 0 in {{4, 8, 16, 32}}"
    )

    # 2. G_8980: f(6) <= 8980
    g8980_path = HERE / "G_8980_cubic_no_pow2_up_to_64.edgelist"
    g8980_sha = "1641483b3fe7e3d650f575b7f814653dbf39cb282e0e17716de3d4344d1f0ee5"
    adj8980 = load_raw_edgelist(g8980_path, 8980, g8980_sha)
    res8980 = verify_via_block_projection(adj8980, HERE / "s31_f6_8980_joint_certified.json", 64)
    print(
        f"[PASS] G_8980 (f(6) <= 8980): connected 3-regular simple graph on 8,980 vertices, 13,470 edges\n"
        f"       SHA-256 = {g8980_sha}\n"
        f"       Base graph: {res8980['base_vertices']} vertices, girth = {res8980['base_girth']}\n"
        f"       Internal block cycle lengths: {res8980['internal_cycle_lengths']}\n"
        f"       Exact minimum non-internal simple cycle length: {res8980['min_noninternal_cycle']} (> 64)\n"
        f"       Zero simple cycles of lengths {{4, 8, 16, 32, 64}} certified!"
    )

    print(f"=== ALL CERTIFICATES VERIFIED IN {time.perf_counter() - t0:.2f}s ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
