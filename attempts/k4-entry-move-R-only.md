# Entry move under (R) only: the one-swap analysis covers about 20% of the main case (2026-11-29)

**Goal.** Prove the entry-move lemma of `k4/one4.md` §15 in its main case: r needs a good; insert r at the start of the
last block B\*; then process the other agents with P-steps first, in ρ's order; then envy-free upgrades.

**Idea tried.** If the agents after r keep ρ's relative order ((R)), serial dictatorship's one-swap property applies.
The run then differs from ρ along a single alternating sequence of fallers and risers (`k4/one4.md` §15). The count
(new needed goods − released ones, K4.ONE4.FCOUNT) would then be bounded along that one sequence.

**Why it does not reach a proof.** (R) is rarely legal in the main case. Moving r first makes the agents that have r's
top among their goods lose a good at once. They then get P-steps earlier than in ρ, which reorders the run.

At n = 4 (`attempts/k4_entry_move_main_case.py`, log `results/k4_entry_move_main_case_n4.log`; 13,501 uncovered runs
in which r needs a good):
- **(R) holds in 2,650 runs (19.6%)**; it fails in 10,851;
- the key drops in 13,437; the other 64 are the G2 exceptions of §15;
- before any upgrade, released − new needed goods is ≥ 1 in 12,051 runs, 0 in 1,438, and −1 in 12.

**What the reordered cascade looks like** (`attempts/k4_entry_move_main_cascade.py`,
`results/k4_entry_move_main_cascade_n4.log`).
- Almost every agent whose pick changes is either:
  - a **riser that moves to its own top**, which in ρ was the pick of an agent that now falls; or
  - a **faller that was frozen in P** and falls to junk, to Y_r, or to the old pick of another faller.
- The commonest shapes are:
  - one faller to junk (3,524 runs);
  - one faller to junk plus one riser to its top (3,488);
  - the same with two risers (2,016).
- Free fallers are rare (for example 94 runs with "fall to junk, was free").

**Smallest example of a reordered cascade:** n = 4, m = 6, sets [[0,2,3,4],[1,2,5],[3,4,5],[3,4,5]],
vals [[3,5,7,6],[2,3,4],[3,2,4],[2,3,4]], one block, order (1, 2, 3, 0).
- Picks: 1 → 5, 2 → 3, 3 → 4, r = q = 0 → 2. Junk {0, 1}. Agents 1, 2 and 3 are frozen, and ω = 1.
- Insert r first: it takes 3, its top.
- Agent 2 has lost 3, so its P-step comes before agent 1's. It takes 5, its top, which was agent 1's pick in ρ.
- Agent 1 then falls to 2 = Y_r, and agent 3 keeps 4.
- Needed goods go from {5, 3, 4} to {5, 3}, so ω goes 1 → 0.

**Consequence for the proof.** A proof of the entry-move lemma must treat the reordered cascade:
- risers moving to their tops;
- the agents displaced by them, falling.

The one-swap single sequence is not enough. The observed structure suggests a matching argument in the released/new
count:
- each faller's old pick was needed in P by the agent that takes it (r or a riser);
- risers at their tops release their needs.

That is the next thing to try.

    python3 attempts/k4_entry_move_main_case.py results/k4_certs_4_n4_1.json.gz
    python3 attempts/k4_entry_move_main_cascade.py results/k4_certs_4_n4_1.json.gz
