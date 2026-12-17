#!/usr/bin/env python3
"""
Independent stdlib-only verification of canonical benchmark graphs and Lean proof hygiene
for the manuscript:
  "Resolution of the Girth-Eight Conjecture and Nonexistence of Efficient Dominating Sets
   at Girth Seven for Well-ve-Covered Graphs"
(companion to Büyükçolak & Kuenzel, arXiv:2612.08962v1).

Zero third-party dependencies. Zero `assert` statements (safe under `python3 -O`).
Compatible with Python 3.8+.
"""

from __future__ import annotations

import itertools
import pathlib
import re
from collections import deque
from typing import Dict, Iterable, List, Set, Tuple


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def build_adj(n: int, edges: Iterable[Tuple[int, int]]) -> List[Set[int]]:
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v, f"invalid edge ({u}, {v}) for n={n}")
        adj[u].add(v)
        adj[v].add(u)
    return adj


def is_connected(adj: List[Set[int]]) -> bool:
    n = len(adj)
    if n == 0:
        return True
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def compute_girth(adj: List[Set[int]]) -> int:
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best


def is_independent(adj: List[Set[int]], S: Set[int]) -> bool:
    for u in S:
        for v in adj[u]:
            if v in S:
                return False
    return True


def closed_neighborhood(adj: List[Set[int]], S: Set[int]) -> Set[int]:
    dom = set(S)
    for u in S:
        dom.update(adj[u])
    return dom


def is_ve_dominating(adj: List[Set[int]], S: Set[int]) -> bool:
    dom = closed_neighborhood(adj, S)
    for u in range(len(adj)):
        if u not in dom:
            for v in adj[u]:
                if v not in dom:
                    return False
    return True


def is_min_ve_dom(adj: List[Set[int]], S: Set[int]) -> bool:
    if not is_ve_dominating(adj, S):
        return False
    for u in S:
        if is_ve_dominating(adj, S - {u}):
            return False
    return True


def is_min_indep_ve_dom(adj: List[Set[int]], S: Set[int]) -> bool:
    return is_independent(adj, S) and is_min_ve_dom(adj, S)


def is_efficient_dom(adj: List[Set[int]], D: Set[int]) -> bool:
    if not is_independent(adj, D):
        return False
    counts = [0] * len(adj)
    for d in D:
        counts[d] += 1
        for v in adj[d]:
            counts[v] += 1
    return all(c == 1 for c in counts)


def reduce_to_min_indep_ve_dom(adj: List[Set[int]], S: Set[int]) -> Set[int]:
    check(is_independent(adj, S) and is_ve_dominating(adj, S), "input set not indep ve-dom")
    cur = set(S)
    changed = True
    while changed:
        changed = False
        for u in sorted(cur):
            if is_ve_dominating(adj, cur - {u}):
                cur.remove(u)
                changed = True
                break
    check(is_min_indep_ve_dom(adj, cur), "reduction did not yield minimal indep ve-dom set")
    return cur


def exact_bitmask_analysis(adj: List[Set[int]]) -> Tuple[Set[int], Set[int], List[Set[int]]]:
    """Exhaustive enumeration of minimal ve-dom, minimal indep ve-dom, and efficient dom sets (n <= 16)."""
    n = len(adj)
    closed_masks = [0] * n
    adj_masks = [0] * n
    edges: List[Tuple[int, int]] = []
    for u in range(n):
        m = 1 << u
        am = 0
        for v in adj[u]:
            m |= 1 << v
            am |= 1 << v
            if u < v:
                edges.append((u, v))
        closed_masks[u] = m
        adj_masks[u] = am

    full = (1 << n) - 1
    ve_dom = bytearray(1 << n)
    indep = bytearray(1 << n)
    eff_sets: List[Set[int]] = []

    for mask in range(1 << n):
        ok_ind = True
        dom = 0
        overlap = False
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if adj_masks[u] & mask:
                ok_ind = False
            if dom & closed_masks[u]:
                overlap = True
            dom |= closed_masks[u]
            m ^= lsb
        indep[mask] = 1 if ok_ind else 0
        if ok_ind and (not overlap) and dom == full:
            eff_sets.append({u for u in range(n) if (mask >> u) & 1})
        undom = full ^ dom
        ok_ve = True
        for u, v in edges:
            if ((undom >> u) & 1) and ((undom >> v) & 1):
                ok_ve = False
                break
        ve_dom[mask] = 1 if ok_ve else 0

    min_ve_sizes: Set[int] = set()
    min_ive_sizes: Set[int] = set()
    for mask in range(1 << n):
        if not ve_dom[mask]:
            continue
        is_min = True
        m = mask
        while m:
            lsb = m & -m
            if ve_dom[mask ^ lsb]:
                is_min = False
                break
            m ^= lsb
        if is_min:
            sz = bin(mask).count("1")
            min_ve_sizes.add(sz)
            if indep[mask]:
                min_ive_sizes.add(sz)
    return min_ve_sizes, min_ive_sizes, eff_sets


def find_all_efficient_dom_sets(adj: List[Set[int]], limit: int = 100) -> List[Set[int]]:
    """Exact MRV backtracking for all efficient dominating sets (exact cover by closed neighborhoods)."""
    n = len(adj)
    closed = [adj[v] | {v} for v in range(n)]
    sols: List[Set[int]] = []

    def backtrack(uncovered: Set[int], available: Set[int], chosen: List[int]) -> None:
        if len(sols) >= limit:
            return
        if not uncovered:
            sols.append(set(chosen))
            return
        best_cands: List[int] = []
        best_len = n + 1
        for v in uncovered:
            cands = [u for u in closed[v] if u in available]
            if not cands:
                return
            if len(cands) < best_len:
                best_len = len(cands)
                best_cands = cands
                if best_len == 1:
                    break
        for u in best_cands:
            cov = closed[u]
            new_unc = uncovered - cov
            bad: Set[int] = set()
            for x in cov:
                bad.update(closed[x])
            new_avail = available - bad
            chosen.append(u)
            backtrack(new_unc, new_avail, chosen)
            chosen.pop()

    backtrack(set(range(n)), set(range(n)), [])
    return sols


def cycle_graph(n: int) -> List[Set[int]]:
    return build_adj(n, [(i, (i + 1) % n) for i in range(n)])


def petersen_graph() -> List[Set[int]]:
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, i + 5))
        edges.append((i + 5, ((i + 2) % 5) + 5))
    return build_adj(10, edges)


def heawood_graph() -> List[Set[int]]:
    # LCF notation [5, -5]^7
    edges = []
    for i in range(14):
        edges.append((i, (i + 1) % 14))
        if i % 2 == 0:
            edges.append((i, (i + 5) % 14))
    return build_adj(14, edges)


def mcgee_graph() -> List[Set[int]]:
    # LCF notation [12, 7, -7]^8 on 24 vertices (unique (3,7)-cage)
    shifts = [12, 7, -7]
    edges = []
    for i in range(24):
        edges.append((i, (i + 1) % 24))
        s = shifts[i % 3]
        j = (i + s) % 24
        if i < j:
            edges.append((i, j))
    return build_adj(24, edges)


def coxeter_graph() -> List[Set[int]]:
    """
    Standard Z_7-cyclic presentation of the 28-vertex, 3-regular, girth-7 Coxeter graph
    on Z_7 x {0, 1, 2, 3} (Biggs 1973; Tutte 1960):
      - (i, 0) ~ (i, 1), (i, 2), (i, 3)   (7 disjoint claws centered at Z_7 x {0})
      - (i, 1) ~ (i ± 1, 1)               (7-cycle, step 1)
      - (i, 2) ~ (i ± 2, 2)               (7-cycle, step 2)
      - (i, 3) ~ (i ± 3, 3)               (7-cycle, step 3)
    """
    edges = []
    for i in range(7):
        c = 4 * i
        edges.append((c, 4 * i + 1))
        edges.append((c, 4 * i + 2))
        edges.append((c, 4 * i + 3))
        edges.append((4 * i + 1, 4 * ((i + 1) % 7) + 1))
        edges.append((4 * i + 2, 4 * ((i + 2) % 7) + 2))
        edges.append((4 * i + 3, 4 * ((i + 3) % 7) + 3))
    return build_adj(28, edges)


def verify_lean_hygiene(root: pathlib.Path) -> None:
    lean_files = sorted(root.glob("WellVECovered/*.lean"))
    root_lean = root / "WellVECovered.lean"
    if root_lean.exists():
        lean_files.append(root_lean)
    check(len(lean_files) == 6, f"expected 6 Lean files, found {len(lean_files)}: {[p.name for p in lean_files]}")
    forbidden = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\bnative_decide\b",
        r"\bunsafe\b",
        r"\bimplemented_by\b",
        r"\bextern\b",
        r"\bpartial\b",
    ]
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        cleaned_chars: List[str] = []
        i = 0
        depth = 0
        in_line_comment = False
        n = len(text)
        while i < n:
            if in_line_comment:
                if text[i] == "\n":
                    in_line_comment = False
                    cleaned_chars.append("\n")
                i += 1
            elif depth > 0:
                if i + 1 < n and text[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif i + 1 < n and text[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        cleaned_chars.append("\n")
                    i += 1
            else:
                if i + 1 < n and text[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif i + 1 < n and text[i : i + 2] == "--":
                    in_line_comment = True
                    i += 2
                else:
                    cleaned_chars.append(text[i])
                    i += 1
        cleaned = "".join(cleaned_chars)
        for pat in forbidden:
            # Note: "#print axioms" uses the plural "axioms", so \baxiom\b permits AxiomAudit.lean.
            m = re.search(pat, cleaned)
            if m:
                fail(f"forbidden token matching {pat!r} found in {path.name}")
    print(f"[PASS] Lean hygiene audit clean across {len(lean_files)} Lean files (0 sorry/axiom/native_decide).")


def main() -> None:
    print("=== Verifying Canonical Benchmark Graphs ===")

    # 1. C_9
    c9 = cycle_graph(9)
    check(is_connected(c9), "C_9 connected")
    check(all(len(c9[v]) == 2 for v in range(9)), "C_9 2-regular")
    check(compute_girth(c9) == 9, "C_9 girth 9")
    ve9, ive9, eff9 = exact_bitmask_analysis(c9)
    check(ve9 == {3}, f"C_9 min ve-dom sizes expected {{3}}, got {ve9}")
    check(ive9 == {3}, f"C_9 min indep ve-dom sizes expected {{3}}, got {ive9}")
    check(len(eff9) == 3, f"C_9 expected 3 efficient dom sets, got {len(eff9)}")
    print(f"[PASS] C_9: n=9, 2-regular, girth=9, well-ve-dominated (all min ve-dom size 3), {len(eff9)} eff-dom sets.")

    # 2. C_8
    c8 = cycle_graph(8)
    check(is_connected(c8), "C_8 connected")
    check(all(len(c8[v]) == 2 for v in range(8)), "C_8 2-regular")
    check(compute_girth(c8) == 8, "C_8 girth 8")
    ve8, ive8, eff8 = exact_bitmask_analysis(c8)
    check(ive8 == {2, 3}, f"C_8 min indep ve-dom sizes expected {{2, 3}}, got {ive8}")
    check(len(eff8) == 0, f"C_8 expected 0 efficient dom sets, got {len(eff8)}")
    print(f"[PASS] C_8: n=8, 2-regular, girth=8, NOT well-ve-covered (min indep ve-dom sizes {sorted(ive8)}).")

    # 3. Petersen graph
    pet = petersen_graph()
    check(is_connected(pet), "Petersen connected")
    check(all(len(pet[v]) == 3 for v in range(10)), "Petersen 3-regular")
    check(compute_girth(pet) == 5, "Petersen girth 5")
    ve_p, ive_p, eff_p = exact_bitmask_analysis(pet)
    check(ve_p == {3}, f"Petersen expected well-ve-dominated with size 3, got {ve_p}")
    check(ive_p == {3}, f"Petersen expected well-ve-covered with size 3, got {ive_p}")
    check(len(eff_p) == 0, f"Petersen expected 0 efficient dom sets, got {len(eff_p)}")
    print(
        f"[PASS] Petersen: n=10, 3-regular, girth=5, well-ve-dominated "
        f"(min indep ve-dom {sorted(ive_p)}, min ve-dom {sorted(ve_p)}, {len(eff_p)} eff-dom sets)."
    )

    # 4. Heawood graph
    hea = heawood_graph()
    check(is_connected(hea), "Heawood connected")
    check(all(len(hea[v]) == 3 for v in range(14)), "Heawood 3-regular")
    check(compute_girth(hea) == 6, "Heawood girth 6")
    ve_h, ive_h, eff_h = exact_bitmask_analysis(hea)
    check(ive_h == {3, 4}, f"Heawood expected min indep ve-dom sizes {{3, 4}}, got {ive_h}")
    check(len(eff_h) == 0, f"Heawood expected 0 efficient dom sets, got {len(eff_h)}")
    print(
        f"[PASS] Heawood: n=14, 3-regular, girth=6, NOT well-ve-covered "
        f"(min indep ve-dom sizes {sorted(ive_h)}, {len(eff_h)} eff-dom sets)."
    )

    # 5. McGee graph (unique (3,7)-cage, 24 vertices)
    mcg = mcgee_graph()
    check(is_connected(mcg), "McGee connected")
    check(all(len(mcg[v]) == 3 for v in range(24)), "McGee 3-regular")
    check(compute_girth(mcg) == 7, f"McGee girth expected 7, got {compute_girth(mcg)}")
    eff_m = find_all_efficient_dom_sets(mcg)
    check(len(eff_m) == 0, f"McGee expected 0 efficient dom sets, got {len(eff_m)}")
    found_sizes_m: Dict[int, Set[int]] = {}
    for start in range(24):
        for step in (1, 5, 7, 11):
            order = [(start + step * k) % 24 for k in range(24)]
            indep_set: Set[int] = set()
            for v in order:
                if all(u not in indep_set for u in mcg[v]):
                    indep_set.add(v)
            mset = reduce_to_min_indep_ve_dom(mcg, indep_set)
            found_sizes_m[len(mset)] = mset
    check({5, 6, 7}.issubset(found_sizes_m.keys()), f"McGee expected {{5,6,7}} subset, got {found_sizes_m.keys()}")
    print(
        f"[PASS] McGee (unique (3,7)-cage): n=24, 3-regular, girth=7, 0 eff-dom sets, "
        f"NOT well-ve-covered (explicit min indep ve-dom sizes {sorted(found_sizes_m.keys())})."
    )

    # 6. Coxeter graph (28 vertices, 3-regular, girth 7, 8 efficient dominating sets, all with quotient K_7)
    cox = coxeter_graph()
    check(is_connected(cox), "Coxeter connected")
    check(all(len(cox[v]) == 3 for v in range(28)), "Coxeter 3-regular")
    check(compute_girth(cox) == 7, f"Coxeter girth expected 7, got {compute_girth(cox)}")
    eff_c = find_all_efficient_dom_sets(cox)
    check(len(eff_c) == 8, f"Coxeter expected exactly 8 efficient dom sets, got {len(eff_c)}")
    D_cox = {4 * i for i in range(7)}
    check(D_cox in eff_c, "canonical D_cox is among the 8 efficient dom sets")
    for D in eff_c:
        check(is_efficient_dom(cox, D) and len(D) == 7, "every Coxeter eff-dom set has size 7")
        check(is_min_indep_ve_dom(cox, D), "every Coxeter eff-dom set is min indep ve-dom")
        # Verify Moore-Cauchy-Schwarz inequality N^2(N-1) <= M^2 (294 <= 441) and quotient G/D = K_7
        N, M = len(D), 28 - len(D)
        check(N * N * (N - 1) == 294 and M * M == 441 and N * N * (N - 1) <= M * M, "Moore-CS check on Coxeter")
        for d1, d2 in itertools.combinations(sorted(D), 2):
            cross = [(u, v) for u in cox[d1] for v in cox[d2] if v in cox[u]]
            check(len(cross) == 1, f"Coxeter quotient blocks ({d1},{d2}) expected 1 edge, got {len(cross)}")
    found_sizes_c: Dict[int, Set[int]] = {len(D_cox): D_cox}
    for start in range(28):
        for step in (1, 3, 5, 9, 11, 13):
            order = [(start + step * k) % 28 for k in range(28)]
            indep_set = set()
            for v in order:
                if all(u not in indep_set for u in cox[v]):
                    indep_set.add(v)
            mset = reduce_to_min_indep_ve_dom(cox, indep_set)
            found_sizes_c[len(mset)] = mset
    check({7, 8, 9}.issubset(found_sizes_c.keys()), f"Coxeter expected {{7,8,9}} subset, got {found_sizes_c.keys()}")
    print(
        f"[PASS] Coxeter: n=28, 3-regular, girth=7, {len(eff_c)} eff-dom sets (all |D|=7 with quotient K_7), "
        f"NOT well-ve-covered (explicit min indep ve-dom sizes {sorted(found_sizes_c.keys())})."
    )

    # 7. Lean hygiene audit
    root = pathlib.Path(__file__).resolve().parent
    verify_lean_hygiene(root)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
