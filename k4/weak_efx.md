# The k = 4 dead ends of EFX₀ under weak EFX

Question: do the obstructions found for EFX₀ at k = 4 also block *weak* EFX (Caragiannis et al.: agent i may remove
only goods g with v_i(g) > 0)? A *dead end* is a junk-free partial allocation, EFX (of the given kind) among its
bundles, that no complete allocation of the same kind weakly dominates (v_i(X_i) ≥ v_i(Y_i) for every agent i). From
a dead end, no sequence of Pareto moves followed by any placement of the pool can succeed (`attempts/k4-ls-dead-end.md`).

Evidence only (PROMPT.md §5 rule 3).

| check | EFX₀ | weak EFX | artifact |
|---|---|---|---|
| K4.LS.DEAD (n = 4, m = 7): complete allocations that weakly dominate the dead end | 0 | 4 | `k4/weak_efx_deadends.py`, `results/k4_weak_efx_deadends.log` |
| the 19 logged LS4 failure states (`results/k4_ls4_failures_4_pure.tsv`): weakly dominated by some complete allocation | 11 of 19 | 19 of 19 | same |
| every junk-free partial allocation of those 19 distinct instances: dead ends | 11 | 0 | `k4/weak_efx_all_deadends.py`, `results/k4_weak_efx_all_deadends.log` |
| 1,000,000 sampled strict profiles of the 500 n = 4 cores with m ≤ 7 (`k4/ls4_deadend.c`): profiles with a dead end | 34 (`results/k4_ls4_deadend_4_sample.log`; rerun from the patched source, same seeds: 34) | 0 | `k4/ls4alg.c -DWEAK`, `results/k4_weak_efx_deadend_4_sample.log` |

**Reading.** On these instances the zero-value loophole removes every dead end: weak EFX lets a good worth 0 to an
agent sit in a bundle that would otherwise threaten it, which is exactly the configuration that blocks EFX₀ here. So
the k = 4 obstruction found for Pareto local search is specific to EFX₀. This is consistent with Viswanathan and
Mehta's claim of weak EFX for at most four relevant goods (extended abstract), and it says nothing about EFX₀ at
k = 4, which stays open.

Reproduce:

    python3 k4/weak_efx_deadends.py
    python3 k4/weak_efx_all_deadends.py
    cd k4 && python3 ls4alg_run.py ../results/k4_certs_4_pure.json.gz ../results/k4_certs_4_n4_3.json.gz \
        ../results/k4_certs_4_n4_2.json.gz ../results/k4_certs_4_n4_1.json.gz --prog=ls4_deadend --defs=-DWEAK \
        --sample=2000 --maxm=7 --jobs=4
