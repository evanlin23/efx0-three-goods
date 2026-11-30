# TARGET₄¹: at most one 4-good agent (proof focus from 2026-11-28)

Workstream `proof/k4-one4`. This synthesizes where TARGET₄ for instances with at most one 4-good agent q stands, and
what is left. Everything cited is on main: `k4/c4.md` (PR #33), `k4/c4one.md` (PR #37), K4.ONE.FRAME (Lean, PR #39).

## The reduction chain (all proved except one link)

TARGET₄¹ ⟸ C₄¹∃ (K4.ONE.FRAME, Lean) ⟸ **Exchange Lemma X** (or its state form X\*) + the theorems of K4.C4.AB / K4.C4.AO
(`k4/c4one.md` §6, Corollary; written, refereed). Lemma X:
- a run of Phase 1 that the theorems do not cover (ω ≥ 1 and none of A₄, B₄, B₄ʷ, A₄ᵀ, A₄⁺(o) applies)
- can be changed at one insertion step so that the run is covered or key(τ) = (ω, q frozen, −pos(q)) drops.

**Lemma X is the only open link.** It holds on all data: every insertion sequence of every certified core with one
4-good agent and n ≤ 5 (5.78·10⁹ run–profile pairs at n = 5), also over runs with P-steps in any order. The stronger
X′ holds from index order on all 26,866 n = 6 cores (5.47·10¹⁰ profiles).

## What is proved toward Lemma X (X\* form)

The four moves Ω, Ω_q, Ψ, Ψ_q (`k4/c4one.md` §6) give a key-decreasing move on the share of uncovered runs below:

| runs | n = 3 | n = 4 | n = 5 |
|---|---|---|---|
| LB's P-step key | 90% | 80% | 80% |
| P-steps in any order | 90% | 73% | 62% |

## The residual cases: where a proof of X must add a move

`k4/one4_residual.py` lists the uncovered runs to which none of Ω (any x), Ω_q, Ψ, Ψ_q applies. Log
`results/k4_one4_residual_n3.log`, LB's key, n = 3.
- **218 residual runs at n = 3:** 206 in class G2 (LB⁺'s bad case with r = q exposed after the rotation) and 12 in
  "q frozen, no need chain to r". This matches `k4/c4one.md` (2,134 − 1,916).
- **Smallest residual instance** (class G2): n = 3, m = 5, sets [[0,2,3,4],[1,3,4],[2,3,4]], q = agent 0.
  - Values: q = (good 0: 3, good 2: 6, good 3: 5, good 4: 7); agent 1 = (1: 2, 3: 3, 4: 4); agent 2 = (2: 3, 3: 2, 4: 4).
  - Insertion order (1, 2, 0) gives picks q → 3 (its c), 1 → 4, 2 → 2 (q's top a = 4 and b = 2 are taken), with junk
    {0, 1} and agents 1, 2 frozen (q needs both their picks).
  - This is not a rotation along one need chain: q's two needed goods are held by two different agents, each holding
    its own top or second good.
  - The same sets carry the G2 instance quoted in `k4/c4one.md` §6 that Lemma Ψ handles, with values
    [[2,8,3,4],[2,3,4],[4,2,3]].

## 2. Two new moves: Lemmas Ω⁺ and Ψ⁺ (written proofs, 2026-11-28; not yet refereed)

Both relax one hypothesis of a refereed lemma of `k4/c4one.md` §6, keeping that lemma's run ρ′ (Step 1), and change
only its count. Notation as there: P is the state after a run ρ of Phase 1 (P-steps in any order) and envy-free
upgrades, ω = |J| − S, and "needs" means "ranks above its own pick".

**Compensation condition (C).** Besides a_x, x needs a good g that is the pick Y_h of an agent h with h ∉ U, h ≠ x,
h not on the move's chain, and in P no agent other than x needs g. This needs x to need at least two goods, so x holds
its third good or lower: a 3-good agent holding its c, or q holding c_q or d_q. In the residual runs it is usually q.

**Lemma Ω⁺.** Assume Lemma Ω's hypotheses (H1), (H2), (H2c), (H4) and (H5′). In place of (H3), assume that (H3) holds
or (C) holds for the need chain. Then the conclusion of Lemma Ω holds: some run ρ′ of Phase 1, equal to ρ before β,
followed by envy-free upgrades, reaches P′ with ω(P′) ≤ ω(P) − 1.

*Proof.* Lemma Ω's Step 1 (the run ρ′) and Step 2 (replay ρ's upgrades, then upgrade ℓ with c_ℓ, giving P″) never use
(H3), so they stand. Its count gives |J(P″)| = |J(P)| − 1 without (H3). (H3) was used only to keep x's slot. If (H3)
fails, use (C):
- *x:* in P, x is free with a pick (H2), so it has cap 1. In P″ it holds a_x and may be frozen: it loses at most 1.
- *h:* in P, h is frozen (x needs g = Y_h) and has no slot. In P″, h still holds g: it is off the chain and not
  upgraded, and Step 1 keeps every other agent's pick. Nobody needs g in P″:
  - x holds its top, so it needs nothing;
  - ℓ is upgraded;
  - a middle chain agent x_i needs only goods it ranks above Y_{x_{i−1}}, which by (H2c) are picks of chain agents,
    and h is off the chain;
  - every off-chain agent keeps its pick, so its needs are those of P, which exclude g by (C).

  So h is free with a pick: it gains 1.
- *Everyone else:* NA(P″) ⊆ NA(P) (Lemma Ω, Step 2), and every off-chain agent other than x keeps its base. So none of
  them loses a slot. The chain agents ℓ, x₁, …, x_{s−1} had no slot in P.

So S(P″) ≥ S(P) and ω(P″) ≤ ω(P) − 1. Further envy-free upgrades never raise ω. ∎

**Lemma Ψ⁺.** Assume Lemma Ψ's hypotheses (Ψ1), (Ψ2) and (Ψ5) for x and its fall chain y₀, …, y_k. In place of (Ψ3)
and (Ψ4), assume (C) for the fall chain. Then some run ρ′ of Phase 1, equal to ρ before β, followed by envy-free
upgrades, reaches P′ with ω(P′) ≤ ω(P) − 1. In ρ′, x takes a_x, each y_i takes g_i, and y_k is not upgraded.

*Proof.* Lemma Ψ's Step 1 uses only (Ψ1), (Ψ2) and (Ψ5), so it stands. Replay ρ's upgrades, valid as in Lemma Ψ, and
skip y_k's upgrade. Call the result P″.
- *Junk:* J(P″) = (J(P) ∪ {Y_x}) ∖ {g_k}. If g_k = Y_x this is J(P). Otherwise g_k ∈ J(P) and Y_x ∉ J(P). Either way
  |J(P″)| = |J(P)|.
- *y_k* holds g_k, and nobody needs g_k in P″:
  - g_k is junk in P (I2) or equals Y_x (Ψ1), so off-chain agents, whose needs are unchanged, do not need it;
  - each y_i needs only goods in {Y_{y₀}, …, Y_{y_i}} (Lemma Ψ, Step 2), and g_k is none of them;
  - x needs nothing.

  y_k was frozen in P (Ψ2), so it gains 1.
- *x* had cap 1 in P (Ψ1) and may now be frozen (y₀ needs a_x): it loses at most 1.
- *h* gains 1, by the argument of Lemma Ω⁺: the fall chain's agents need only chain picks, and h is off the chain.
- *Everyone else:* NA(P″) ⊆ NA(P), so no other off-chain agent loses a slot. y₀, …, y_{k−1} were frozen in P.

So S(P″) ≥ S(P) + 1 and ω(P″) ≤ ω(P) − 1. Further envy-free upgrades never raise ω. ∎

**Checked** (`k4/one4_omega_plus.py`; logs `results/k4_one4_omega_plus_n3.log`, `results/k4_one4_omega_plus_n4.log`;
LB's P-step key, every insertion sequence). The check reuses `k4/c4tools/c4omega1.py`'s verification, replacing only
the (H3) test (Ω⁺) and the (Ψ3)/(Ψ4) tests together with the upgrade of y_k (Ψ⁺), by source substitution. For every
residual run where the new hypotheses hold, it rebuilds ρ′, checks that it is a run of Phase 1 with the stated picks,
replays the upgrades, and checks ω′ ≤ ω − 1. There were **0 proof-step failures**.

| n | residual runs (no Ω, Ω_q, Ψ, Ψ_q) | handled by Ω⁺ / Ψ⁺ | uncovered runs with a key-decreasing move: before → after |
|---|---|---|---|
| 3 | 218 | 142 (44 / 98) | 1,916 → 2,058 of 2,134 (89.8% → 96.4%) |
| 4 | 5,843 | 1,640 (384 / 1,256) | 24,058 → 25,698 of 29,901 (80.5% → 85.9%) |

By class at n = 4, Ω⁺/Ψ⁺ handle:
- G2: 862 of 2,657;
- q frozen, (i)/(ii) of B₄ʷ fail: 154 of 892;
- q frozen, no chain to r: 624 of 2,134;
- (Tb): 0 of 160.

Still residual at n = 3: 64 G2 runs and 12 "q frozen, no chain to r" runs. In the latter, q leads its block, so
neither lemma applies with x = q.

**Lemma Ψ⁺⁺** (written proof, 2026-11-28; not yet refereed). Assume Lemma Ψ's hypotheses (Ψ1), (Ψ2), (Ψ3) and (Ψ5),
with (C) for the fall chain in place of (Ψ4). Then the conclusion of Lemma Ψ holds: ω(P′) ≤ ω(P) − 1.

*Proof.* Lemma Ψ's Step 1 and Step 2, including y_k's upgrade with {g_k, c}, use neither (Ψ4) nor (C), so they stand.
The count:
- |J(P″)| = |J(P)| − 1, as in Lemma Ψ.
- x had one slot (Ψ1) and loses at most it.
- h gains one, by the argument of Lemma Ω⁺: the chain agents need only chain picks, h is off the chain, and nobody
  else needs g by (C).
- y_k is upgraded, so it has no slot, and it had none in P (frozen).
- The other chain agents were frozen in P, so they can only gain.
- NA(P″) ⊆ NA(P), so no one else loses a slot.

So S(P″) ≥ S(P), ω(P″) ≤ ω(P) − 1, and further envy-free upgrades never raise ω. ∎

It handles no run at n = 3 and 809 at n = 4 (789 G2, 20 q frozen with (i)/(ii) failing), with 0 proof-step failures
(`k4/one4_omega_plus.py`, which now tries (C) also when (Ψ3) holds and (Ψ4) fails; `results/k4_one4_omega_plus_n4.log`).

## 3. What is left at n = 3 after Ω⁺ and Ψ⁺ (2026-11-28 17:40 UTC)

There are 76 residual runs on 76 distinct profiles (12 + 64). For each, every EFX₀ allocation was enumerated by brute
force (k3algo.raw_efx0). Write q's goods a > b > c > d; q is *flat* if a < c + d.

| class | profiles | q flat | some EFX₀ allocation gives q its top |
|---|---|---|---|
| q frozen, no chain to r | 12 | 12 | 8 (4 have none) |
| G2 | 64 | 16 | 64 |

- **q frozen, q leads its block (12).** q is flat in every one. In 4 of them no EFX₀ allocation lets q keep its top:
  q must take a lower pair. Phase 1 cannot produce that. Whenever q loses a good it gets a P-step at once, and so it
  ends on a or b. And q's pair {c, d} is never envy-free for q (c + d < a + b), so no envy-free upgrade gives it. So the covered runs
  that Lemma X′ finds for them (on the data) must reach that allocation through the rotation theorems: B₄ʷ, with q
  rotated and taking its goods in W as owner, or an owner holding the lower set. A move for this class must likewise
  use q *refusing* its top for {c, d}, the upper-set phenomenon of `k4/vm.md` §5.3 (S1). That is not a run of Phase 1
  alone.
  - Smallest: n = 3, m = 6, sets [[0,2,4,5],[1,3,5],[3,4,5]], vals [[3,5,7,6],[2,3,4],[3,4,2]] (q = agent 0: a = good
    4 (7), b = 5 (6), c = 2 (5), d = 0 (3)), insertion order (0, 2, 1).
  - All 12 EFX₀ allocations give good 4 to agent 2, for example ({0, 2}, {1, 5}, {3, 4}).
- **G2 (64).** These are mostly non-flat q (48 of 64), and some EFX₀ allocation always gives q its top. They need a move
  of another kind than Ω⁺/Ψ⁺: Ω fails on (H2) (no chain from the leader ending at a_q), and Ψ⁺ fails on (C) or (Ψ5).

## 4. Lemma Ψᵘ: the falling chain with an upgraded grabber (written proof, 2026-11-28; not yet refereed)

All 64 G2 runs left at n = 3 have one shape (§3, `k4/one4_psi_u.py`): q holds b_q, and exactly one other agent u ranks
b_q above its Phase 1 pick. That agent is upgraded, and b_q is its top. Lemma Ψ fails there on (Ψ1) alone. In the
smallest case (n = 3, m = 6, sets [[0,2,4],[1,3,5],[2,3,4,5]], vals [[2,3,4],[2,3,4],[2,4,5,8]], order (1, 2, 0)),
inserting q first gives q its top, u its top b_q (u returns its pair), and the holder of a_q a junk good that it upgrades
with. That gives ω 1 → 0.

**Lemma Ψᵘ.** Let P, x ∉ U with Y_x below a_x, and the fall chain y₀ (the holder of a_x), …, y_k be as in Lemma Ψ.
Suppose:
- **(Ψᵘ1)** Exactly one agent u ≠ x ranks Y_x above its Phase 1 pick. Moreover:
  - u ∈ U, with base {Y_u, g_u};
  - Y_x = a_u;
  - no agent other than u ranks Y_u above its Phase 1 pick.
- **(Ψ2)** As in Lemma Ψ (the y_i lie in x's block, are not upgraded, are frozen in P, and are distinct and ≠ x; also
  u is not on the chain). In addition, **g_k is junk in P**, so g_k ≠ Y_x.
- **(Ψ3), (Ψ4)** As in Lemma Ψ.
- **(R)** This order is a run of Phase 1 in the general sense of `k4/c4.md` §1: ρ's prefix before x's block β; x;
  y₀, …, y_k; then every other agent in ρ's order. At each step, if some unprocessed agent has lost a good, the
  processed agent is one of them.

Then some run ρ′ of Phase 1 followed by envy-free upgrades reaches P′ with ω(P′) ≤ ω(P) − 1. In ρ′:
- x takes a_x;
- y_i takes g_i;
- u takes Y_x = a_u;
- every other agent keeps its pick.

*Proof. The picks.* Take ρ′ to be the order of (R).
- x is inserted at β's start. Every good of β's agents is then available (B1), and a_x = Y_{y₀} with y₀ ∈ β, so x
  takes a_x.
- The y_i then take the g_i, as in Lemma Ψ's Step 1.
- For every later agent p, compare the goods taken in ρ′ before p's turn with those taken in ρ before p's turn.
  ρ′ has taken more of the following:
  - chain picks;
  - g_k (junk);
  - a_x (taken by x).

  In ρ, p either found these taken or did not prefer them to Y_p: in ρ every good p ranks above Y_p was gone at p's
  turn. So none of them changes p's choice.
- ρ′ may have taken fewer of the following:
  - Y_x, until u's turn: by (Ψᵘ1) only u ranks it above its pick;
  - Y_u, once u has passed: by (Ψᵘ1) no other agent ranks it above its pick.
- And Y_p itself is not taken before p's turn. x, the y_i and u take a_x, the g_i and Y_x, none of which is Y_p.
- So every p ≠ u takes Y_p, and u, finding its top Y_x available, takes it.

*The state.* Replay ρ's upgrades except u's. Each stays valid: the agent keeps its pick and its needs; its second good
is still junk (it lies in J₀ and is not g_k, since g_k ∈ J(P)); and NA only shrinks. The last point holds because:
- x and u need nothing (they hold their tops);
- each y_i needs only goods in {Y_{y₀}, …, Y_{y_i}}, by the definition of g_i, and these were needed in ρ;
- everyone else keeps its pick.

Then upgrade y_k with {g_k, c} (Ψ3). g_k is needed by nobody, since it is junk in P (I2) and the chain agents need only
chain picks. Call the result P″.

*Counting.*
- **Junk:** J(P″) = (J(P) ∪ {g_u, Y_u}) ∖ {g_k, c}, with g_u, Y_u ∉ J(P) and g_k ≠ c in J(P). So |J(P″)| = |J(P)|.
- **u** had no slot in P (upgraded). In P″ it holds a_u = Y_x, and nobody needs Y_x:
  - x holds a_x;
  - a chain agent y_i ranking Y_x above g_i would have g_i = Y_x by the definition of g_i, contradicting (Ψ2);
  - everyone else ranks Y_x as in P, and by (Ψᵘ1) only u ranked it above its pick.

  So u is free with a pick: **+1**.
- **x** had one slot in P: only u ∈ U ranked Y_x above its pick, so Y_x ∉ NA(P).
  - If k = 0, y₀ is upgraded and needs nothing, and by (Ψ4) nobody else needs a_x. So x keeps its slot.
  - If k ≥ 1, x may lose its slot (y₀ needs a_x). But y_{k−1} gains one: it now holds Y_{y_k}, which y_k (upgraded)
    does not need, which no off-chain agent needs (Ψ4), and which no y_j with j < k − 1 ranks above g_j.
- **y_k** has no slot in P (frozen) or in P″ (upgraded).
- **Everyone else** keeps its base, and NA(P″) ⊆ NA(P) on their picks, so none of them loses a slot.

So S(P″) ≥ S(P) + 1 and ω(P″) ≤ ω(P) − 1. Further envy-free upgrades never raise ω. ∎

(R) is assumed, not derived. Lemmas Ω and Ψ derive their (R) from (H4) and (H5′), and a version of Lemma Ψᵘ with u
handled inside (H4) is the natural next step. On the data (R) always holds where the other hypotheses do.

**Checked** (`k4/one4_psi_u.py`, own realization and count check, c4trace's upgrades). On the 64 G2 runs left at n = 3
after Ω⁺/Ψ⁺ it applies to all 64: (R) holds, the picks are as stated, and ω drops. Log `results/k4_one4_psi_u_n3.log`.
At n = 4 (`results/k4_one4_psi_u_n4.log`), on the 4,203 runs Ω⁺/Ψ⁺ leave, it applies to 448:
- G2: 248 of 1,795;
- q frozen with (i)/(ii) of B₄ʷ failing: 144 of 738;
- q frozen with no chain to r: 56 of 1,510.

In 72 further q-frozen runs the other hypotheses hold but the order of (R) is not a run of Phase 1 (an insertion while
an agent has lost a good). These are outside the lemma's scope, not counterexamples to it. Share at n = 4: 26,146 of
29,901 (87.4%).

**After Ω⁺, Ψ⁺ and Ψᵘ, 12 runs remain at n = 3**, all "q frozen, q leads its block" with flat q (§3). Share of uncovered
n = 3 runs with a key-decreasing move: 2,122 of 2,134 (99.4%).

## 5. Re-rooting: the 12 q-frozen runs at n = 3 are covered by Theorem B₄ʷ (2026-11-28, computational)

In the 12 runs left at n = 3 (q frozen, q leads its block, no need chain to r, q flat), q's need chains end at a terminal
t ≠ r. **The move: insert first, in q's place, the agent z holding b_q** (`k4/one4_reroot.py`).
- q then loses b_q, gets a P-step at once, and takes a_q.
- The agent needing a_q comes last and becomes the new r, so there is a need chain q → … → r.

In all 12 runs, at the new run's state (after envy-free upgrades to a fixpoint), every hypothesis of **Theorem B₄ʷ**
(`k4/c4.md` §4a, refereed) holds:
- q is frozen and exposed;
- there is a need chain to r;
- (i) holds, and (ii) holds in one of its simple forms;
- r has three goods.

So the rotation (q takes O = R_q ∩ W, as owner) gives a valid owner. As an independent check, a brute-force search
finds an EFX₀ completion of the rotated pre-allocation in each case. Log `results/k4_one4_reroot_n3.log`.

This step is *not* yet a lemma. Whether B₄ʷ applies after re-rooting is checked case by case, not proved in general.
In the smallest case (n = 3, m = 6, §3) the B₄ʷ completion is ({0, 2}, {1, 5}, {3, 4}): q takes its lower pair {c, d}
(8 > 7 = a), which is exactly the upper-set allocation that §3 said a Phase 1 run cannot reach without a rotation.

**At n = 4** (`results/k4_one4_reroot_n4.log`; the q-frozen runs left after Ω⁺, Ψ⁺ and Ψᵘ):

| class | B₄ʷ applies after re-rooting (EFX₀ completion found) | does not apply |
|---|---|---|
| q frozen, no chain to r | 368 of 1,454 | 1,086 |
| q frozen, (i)/(ii) of B₄ʷ fail | 0 of 594 | 594 |

The 1,086 + 594 runs where it does not apply break down as:
- b_q is not held by anyone: 730;
- q is no longer frozen after re-rooting: 312;
- (i) fails: 180;
- no need chain to r: 238;
- q is not exposed: 192;
- (ii) fails in its simple forms: 28.

**The key** (`k4/one4_reroot.py`, rerun with an ω comparison). Of the 312 runs where q is no longer frozen after
re-rooting:
- 288 have a smaller ω and 20 an equal ω. Either way key(τ) = (ω, q frozen, −pos(q)) drops, which is a step of
  Lemma X.
- 4 have a larger ω.

**Owner r after re-rooting** (EVIDENCE, brute force). In the 192 re-rooted runs where q is frozen but not exposed, the
pre-allocation with owner r has an EFX₀ completion in 184. That is consistent with Theorem A₄ (no exposed 4-good agent
makes r a valid owner outside LB⁺'s bad case), but A₄'s hypotheses were not checked here.

Share of uncovered n = 4 runs with a proved move, a B₄ʷ re-rooting or a key-lowering re-rooting: 26,822 of 29,901
(89.7%). With the 184 owner-r completions it is 90.3%, but that part is evidence only.

**Status at n = 3 (one 4-good agent, LB's key, every insertion sequence).** Every uncovered run (2,134) now has one of:
- a move proved in writing: Ω, Ω_q, Ψ, Ψ_q (refereed); Ω⁺, Ψ⁺, Ψᵘ (§2, §4, not yet refereed);
- or a re-rooting after which the refereed Theorem B₄ʷ applies, checked per case (12 runs).

Turning the re-rooting into a lemma, with its B₄ʷ hypotheses derived, would make Lemma X\* at n = 3 a written
argument case by case.

## 6. Changing the first insertion step: where every remaining n = 4 run stands (2026-11-28 21:36 UTC)

`k4/one4_firstins.py` (logs `results/k4_one4_firstins_n3.log`, `results/k4_one4_firstins_n4.log`) takes every run left
after Ω, Ω_q, Ψ, Ψ_q, Ω⁺, Ψ⁺ and Ψᵘ. For each, it tries every agent z as the first insertion, which is a τ′ of Lemma X
(one changed insertion step, then index order). It records the best outcome:
- **B₄ʷ**: the refereed theorem's hypotheses hold for q, checked per case, and the rotated completion is EFX₀;
- **key drops**: ω falls, or stays equal with q no longer frozen.

| n | runs left | B₄ʷ after the change | key drops after the change | nothing |
|---|---|---|---|---|
| 3 | 12 | 12 | 0 | 0 |
| 4 | 3,755 | 1,015 | 2,740 | **0** |

Every n = 4 run left has one or the other. By class:
- G2: 219 B₄ʷ, 1,328 key;
- (Tb): 160 key;
- q frozen, (i)/(ii) fail: 594 key;
- q frozen, no chain: 796 B₄ʷ, 658 key.

**What this does and does not establish.** Take one 4-good agent, LB's P-step key, and every insertion sequence. At
n = 3 and n = 4, every uncovered run has one of:
- **(a)** a move proved in writing: Ω, Ω_q, Ψ, Ψ_q (refereed); Ω⁺, Ψ⁺, Ψᵘ (not yet refereed). This covers 2,122 of
  2,134 runs at n = 3 and 26,146 of 29,901 at n = 4.
- **(b)** a first-insertion change after which the refereed Theorem B₄ʷ applies, its hypotheses checked per case: 12
  runs at n = 3 and 1,015 at n = 4.
- **(c)** a first-insertion change that lowers key(τ), checked per case: 0 runs at n = 3 and 2,740 at n = 4.

(c) is just Lemma X's own step, verified by computation; Lemma X was already known to hold on these data. So (c) adds
no proof, only a map: these 2,740 runs (9.2% of the uncovered n = 4 runs) are where structural lemmas are still
missing. (a) and (b) together reach 100% at n = 3 and 90.8% at n = 4.

**After Lemma Ψ⁺⁺** (§2; rerun 22:38 UTC, `results/k4_one4_firstins_n4.log`):
- (a): 26,955 of the 29,901 uncovered n = 4 runs (90.1%);
- (b): 881 (G2 85, q frozen no chain 796);
- (c): 2,065 runs (6.9%): (Tb) 160, G2 673, q frozen with (i)/(ii) failing 574, q frozen no chain 658;
- nothing: 0.

(a) and (b) together reach 93.1% at n = 4.

## 7. Lemma Ψᴿ: the falling chain with the realization hypothesis (written proof, 2026-11-28; not yet refereed)

All 160 (Tb) runs of §6's class (c) have one shape. q sits at position 1, holds b_q, and Lemma Ψ's hypotheses (Ψ1)–(Ψ4)
hold for x = q, but (Ψ5) fails: some agent of q's block that loses nothing from the move does not hold its top. (Ψ5)
asks that such "detached" agents hold their tops, because Lemma Ψ's run ρ′ reorders the block: attached agents first,
then moved blocks, then detached agents. If instead ρ′ keeps ρ's relative order after the chain, as in Lemma Ψᵘ, no
condition on detached agents is needed: the picks argument works for any agent that comes after the chain. All that is
needed is that this order is a legal run.

Smallest case: n = 4, m = 7, sets [[0,2,3],[1,5,6],[2,3,4,6],[4,5,6]], vals [[2,3,4],[2,4,3],[2,8,3,4],[3,4,2]] (q = agent 2,
a_q = good 3, b_q = good 6), one block, order (0, 2, 1, 3), picks (3, 5, 6, 4), junk {0, 1, 2}, agents 0 and 1 frozen, ω = 1.
- Agent 3 is detached and holds 4, not its top 5. So (Ψ5) fails.
- The order (q, 0, 1, 3) gives q → 3, 0 → 2, 1 → 5, 3 → 4. This is a run: 1's step is an insertion, and at that point
  no unprocessed agent has lost a good. Then 3 has lost 5.
- Upgrading agent 0 with {2, 0} gives junk {1, 6}, with q and 3 free. So ω = 0.

**Lemma Ψᴿ.** Let P, x and the fall chain y₀, …, y_k be as in Lemma Ψ (`k4/c4one.md` §6). Suppose (Ψ1) and (Ψ2) hold,
and
- **(R)** the order "ρ's prefix before x's block β; x; y₀, …, y_k; every other agent in ρ's relative order" is a run
  of Phase 1 in the general sense of `k4/c4.md` §1. That is, at each step where the processed agent has lost no good,
  no unprocessed agent has lost a good.

More generally, it is enough to assume
- **(R\*)** some order ≺ of the other agents (not x, not the y_i) makes "ρ's prefix; x; y₀, …, y_k; the other agents
  in the order ≺" a run of Phase 1, with z ≺ p whenever p ranks Y_z above Y_p (every good of R_p, if p has no pick).
  This hypothesis is (R) when ≺ is ρ's relative order: an agent p that ranks Y_z above Y_p found Y_z taken at its
  turn in ρ, so z precedes p in ρ.

Then in this run ρ′, x takes a_x, each y_i takes g_i, and every other agent keeps its pick. Moreover:
- **(Ψ)** if (Ψ3) and (Ψ4) also hold, the conclusion of Lemma Ψ holds: ω(P′) ≤ ω(P) − 1;
- **(Ψ⁺⁺)** if (Ψ3) and (C) hold, the conclusion of Lemma Ψ⁺⁺ holds;
- **(Ψ⁺)** if (C) holds, the conclusion of Lemma Ψ⁺ holds (y_k not upgraded);
- **(Ψ_q)** if y_k = q and (Ψ3) fails, the conclusion of variant Ψ_q holds: ω(P′) ≤ ω(P) with q not frozen.

*Proof. The picks.* The prefix is ρ's.
- x is inserted at β's start, where ρ inserted β's leader. The same goods are taken, so the step is legal, and every
  good of β's agents is available (B1). So x takes a_x.
- Each y_i has lost Y_{y_i} (to x if i = 0, else to y_{i−1}), so its step is a P-step. At its turn the goods taken in
  β are Y_{y₀}, …, Y_{y_i}, so it takes g_i, as in Lemma Ψ's Step 1.
- Every later agent p takes Y_p, by induction along ρ′ (under (R\*); (R) is the case of ρ's relative order):
  - *Y_p is available.* Before p, ρ′ has taken the prefix picks, a_x = Y_{y₀}, the g_i (Y_{y_{i+1}} for i < k, and g_k,
    which is junk in P or Y_x), and the picks Y_z of earlier agents. None is Y_p, since p ≠ y_0, …, y_k and Y_p is
    neither junk nor Y_x.
  - *Every good h that p ranks above Y_p is taken.* In ρ, h was taken before p's turn by some z, with Y_z = h.
    - z ≠ x, since by (Ψ1) no agent ranks Y_x above its pick.
    - If z = y_i, then h = Y_{y_i} is taken in ρ′ by x or y_{i−1}, before every later agent.
    - Otherwise z is in the prefix (same pick in ρ′) or is another agent, so z ≺ p by (R\*), and z takes Y_z = h by
      induction.

  (When p has no pick, the same argument shows all of R_p is taken.) Agents in later blocks are covered by the same
  induction. Block boundaries play no role once (R\*) gives legality. Only the picks enter the count, so the new
  blocks do not matter either.

*The state and the count.* The picks are exactly those of Lemma Ψ's Step 1, and the counts of Lemmas Ψ, Ψ⁺⁺, Ψ⁺ and
variant Ψ_q use only those picks and their own count hypotheses, not (Ψ5). So each count goes through word for word:
- replay ρ's upgrades;
- upgrade y_k with {g_k, c} under (Ψ3);
- count.
∎

As in Lemma Ψᵘ, (R) is a hypothesis about ρ and P, not derived. Lemma Ψᵘ is the same argument with one upgraded
grabber u taking Y_x.

**Checked** (`k4/one4_psi_r.py`; logs `results/k4_one4_psi_r_n3.log`, `results/k4_one4_psi_r_n4.log`). For every run
that no written move of §2–§4 covers, and every agent as x, the script:
- checks (Ψ1), (Ψ2) and the count hypotheses, then (R);
- if (R) fails, looks for an (R\*) order by depth-first search;
- simulates ρ′ and checks the stated picks;
- replays the upgrades and checks the ω drop (or q unfrozen for Ψ_q).

There were **0 proof-step failures**. At n = 3 none of the 12 runs left qualifies (they stay with B₄ʷ, §5). At n = 4,
of the 2,946 runs left:

| class | Ψᴿ applies with (R) | with (R\*) only | of which §6 had only "key drops" | (R\*) fails | other hypotheses fail |
|---|---|---|---|---|---|
| (Tb) | **160** (Ψ) | 0 | 160 | 0 | 0 |
| G2 | 426 (Ψ⁺) | 0 | 347 | 160 | 172 |
| q frozen, (i)/(ii) of B₄ʷ fail | 88 (Ψ⁺) | 0 | 88 | 0 | 486 |
| q frozen, no chain to r | 72 (28 Ψ, 44 Ψ_q) | 184 (Ψ) | 256 | 0 | 1,198 |
| total | 746 | 184 | 851 | 160 | 1,856 |

In the 184 (R\*) runs, ρ's relative order breaks legality: an agent that lost nothing would be inserted while another
had lost a good. Processing that agent's P-step first gives the same picks.

**Recount at n = 4** (one 4-good agent, LB's P-step key, every insertion sequence; 29,901 uncovered runs):
- (a) written moves: 26,955 + 930 = **27,885 (93.3%)**;
- (b) a B₄ʷ first-insertion step, checked per case, and no written move: 881 − 79 = 802;
- (c) only Lemma X's step verified: 2,065 − 851 = **1,214 (4.1%)**. That is G2 326, q frozen with (i)/(ii) failing
  486, and q frozen with no chain 402.

(a) and (b) together reach 28,687 (95.9%). No run is left in class (Tb).

**The 160 G2 runs where (R\*) fails: a rising agent** (next target). These all have one block and x = q processed
last, with ρ = (d, …, q). Inserting q first, the fall chain is one agent y₀ (the holder of a_q), which falls to g₀.
Then an agent z that lost a_q or g₀ gets its P-step before d, takes Y_d, which it needed, and d falls (to junk or to
Y_q). So Ψ's fall chain is combined with an Ω-type rise along the need chain d → z. Under the first-insertion change
ω drops by 2 or 3 in every one of the 160 runs. A lemma for this combined move is not yet written.

## 8. Lemma Ψ⁰: the falling chain with no upgrade, and Ωᴿ (2026-11-29; written proof, not yet refereed)

In all 172 G2 runs where Ψᴿ's realization holds but none of its counts does, x = q, the fall chain has two agents, and
y₁ has no envy-free pair with a junk good, so (Ψ3) fails. Yet under Ψ's own picks ω drops by 2, with no upgrade of the
chain. The reason: y₀'s "fall" goes to a good it ranks above a_x (in the smallest case, its top), so y₀ does not need
a_x afterwards, and x keeps its slot.

Smallest case: n = 4, m = 7, sets [[0,1,3,4],[2,3,6],[2,5,6],[4,5,6]], vals [[2,3,4,8],[2,3,4],[3,4,2],[2,4,3]], one
block, order (1, 2, 3, 0).
- Picks (q = 0): 1 → 6, 2 → 5, 3 → 4, q → 3. Junk {0, 1, 2}; agents 1, 2 and 3 are frozen; ω = 2.
- With x = q, the fall chain is y₀ = 3 (to 5) and y₁ = 2 (to junk 2).
- The run (q, 3, 2, 1) gives q → 4, 3 → 5, 2 → 2, 1 → 6. Then q, 1 and 2 are free, junk is {0, 1, 3}, and ω = 0.

**Lemma Ψ⁰.** Let P, x and the fall chain y₀, …, y_k (ending at g_k) be as in Lemma Ψ. Assume (Ψ1), (Ψ2), the
realization (R\*) of §7 and
- **(Ψ0)** in P, no agent other than x and the y_i needs a_x, and no y_i ranks a_x above g_i.

Then the run ρ′ of §7, followed by ρ's upgrades and envy-free upgrades, reaches P′ with ω(P′) ≤ ω(P) − 1. y_k is not
upgraded.

*Proof.* By §7, ρ′ gives x → a_x, y_i → g_i, and every other agent keeps its pick. Replay ρ's upgrades. They stay
valid, as in Lemma Ψ: NA only shrinks, and g_k ∈ J(P) is not an upgrade good. Call the result P″.
- *Junk:* J(P″) = (J(P) ∪ {Y_x}) ∖ {g_k}. If g_k = Y_x this is J(P); otherwise g_k ∈ J(P) and Y_x ∉ J(P). Either way
  |J(P″)| = |J(P)|.
- *NA only shrinks:* x needs nothing. y_i needs only goods it ranks above g_i, which lie in {Y_{y₀}, …, Y_{y_i}}, the
  picks of agents frozen in P (Ψ2). Everyone else keeps its pick and its needs.
- *y_k* was frozen in P (Ψ2) and now holds g_k, which nobody needs:
  - if g_k is junk in P, off-chain agents do not need it by (I2); if g_k = Y_x, they do not by (Ψ1);
  - the chain agents need only chain picks;
  - x holds its top.

  So y_k gains one slot.
- *x* had one slot in P (Ψ1). In P″ it holds a_x, which nobody needs by (Ψ0): off-chain agents keep their needs, the
  y_i do not rank a_x above g_i, and upgraded agents need nothing. So x keeps its slot.
- *Everyone else* keeps its base. NA(P″) ⊆ NA(P), so no other agent loses a slot.

So S(P″) ≥ S(P) + 1 and ω(P″) ≤ ω(P) − 1. Further envy-free upgrades never raise ω. ∎

Ψ⁰ is the slot-for-slot form of variant Ψ_q, which loses x's slot and gains y_k's. (Ψ0) is what keeps x's slot, and it
holds with x = q whenever a_q is needed only by the fall chain and each chain agent's new good beats a_q.

**Checked** (`k4/one4_psi_r.py`, which now tries Ψ⁰ after Ψ, Ψ⁺⁺ and Ψ⁺ and before Ψ_q; logs
`results/k4_one4_psi_r_n3.log`, `results/k4_one4_psi_r_n4.log`). There were 0 proof-step failures. At n = 4, Ψ⁰ applies
to 400 runs:
- G2: 172, all of them with only "key drops" in §6;
- q frozen, no chain to r: 228, of which 140 had a B₄ʷ step and 88 only "key drops".

At n = 3 it applies to none of the 12 runs left.

**Lemma Ωᴿ adds nothing here** (`k4/one4_omega_r.py`, `results/k4_one4_omega_r_n4.log`). This is Lemma Ω and its
variants Ω_q and Ω⁺, with (H4) and (H5′) replaced by (R) or (R\*). It is valid by §7's picks argument, since Ω's count
uses only (H1), (H2), (H2c), and (H3) or (C). But on the 1,616 n = 4 runs left after Ψ⁰ it applies to none:
- G2: no need chain from the leader ends at a_q (160 runs), or (H2c) fails (the rest);
- q frozen: x holds its top or has no pick, some agent ranks Y_x above its pick, or (H1) fails.

So realization was never what blocked Ω on these runs, and no ledger row is added for Ωᴿ.

**Recount at n = 4** (29,901 uncovered runs):
- (a) written moves: 27,885 + 400 = **28,285 (94.6%)**;
- (b) a B₄ʷ first-insertion step and no written move: 802 − 140 = 662;
- (c) only Lemma X's step verified: 1,214 − 260 = **954 (3.2%)**. That is G2 154 (the rising-agent shape of §7), q frozen
  with (i)/(ii) failing 486, and q frozen with no chain 314.

(a) and (b) together reach 28,947 (96.8%).

## 9. Lemma Ψᵈ: the fall chain with a displaced top (2026-11-29; written proof, not yet refereed)

All 160 G2 runs where (R\*) fails (§7, end) have one shape. q is processed last in a single block; d leads it and holds
its top; z is frozen and has Y_d as its top; Y_z is needed only by q. Inserting q first takes a_q from y₀, so z, which
lost a_q or g₀, gets its P-step before d and takes its top Y_d. Then d falls to its second good, which is junk or Y_q.
Before any further upgrade, y₀ and d are free in the new state, and x may have lost its slot. So ω drops by at least 1;
with further upgrades it drops by 2 or 3.

Smallest case: n = 4, m = 6, sets [[0,2,3],[1,2,4,5],[1,4,5],[3,4,5]], vals [[2,3,4],[2,3,8,4],[3,4,2],[4,2,3]] (q = agent 1),
one block, order (0, 3, 2, 1).
- Picks: 0 → 3, 3 → 5, 2 → 4, q → 2. Junk {0, 1}. Agents 0, 2 and 3 are frozen, and ω = 1.
- With x = q, the fall chain is y₀ = 2, which falls to junk 1; z = 3 and d = 0.
- The run (q, 2, 3, 0) gives q → 4, 2 → 1, 3 → 3, 0 → 2 = Y_q. Then y₀ = 2 and d = 0 are free, and ω = 0 before
  further upgrades.

**Lemma Ψᵈ.** Let P, x and the fall chain y₀, …, y_k (ending at g_k) be as in Lemma Ψ, with (Ψ1) and (Ψ2). Let d and z
be agents off the chain, other than x, and not processed before x's block β. Suppose:
- **(D1)** d holds its top, Y_d = a_d; z is frozen in P and its top is a_z = Y_d.
- **(D2)** No agent other than x, z and the y_i ranks Y_z above its Phase 1 pick.
- **(D3)** d's second good b_d is junk in P or equal to Y_x, and b_d ≠ g_k.
- **(Rᵈ)** Some order ≺ of the agents other than x and the y_i makes "ρ's prefix; x; y₀, …, y_k; the others in ≺" a
  run of Phase 1. In it z ≺ d, and for every other agent p:
  - w ≺ p whenever p ranks Y_w above Y_p (w ≠ d);
  - z ≺ p whenever p ranks Y_d above Y_p.

Then in this run ρ′, x takes a_x, each y_i takes g_i, z takes Y_d, d takes b_d, and every other agent keeps its pick.
After ρ's upgrades are replayed, the state P″ has ω(P″) ≤ ω(P) − 1. Further envy-free upgrades never raise ω.

*Proof. The picks.* The prefix, x and the chain go as in §7: x takes a_x and y_i takes g_i, since every good y_i ranks
above g_i is a chain pick. Then follow ≺.
- *z* takes its top Y_d. Nobody took Y_d before: d comes after z, x and the chain take a_x and the g_i (not d's pick,
  since d is off the chain), and the others take their own picks.
- *d* has lost a_d = Y_d to z. Its b_d is still there: if it is junk in P, no one takes it (x, the chain, z and the
  others take a_x, the g_i with b_d ≠ g_k, Y_d and their own picks). If it is Y_x, x gave it back, and b_d ≠ g_k. So d
  takes b_d.
- *Every other p* takes Y_p, by induction along ≺:
  - Y_p is still there. It is none of a_x, the g_i, Y_d or b_d, and no one else takes it.
  - Each good h that p ranks above Y_p was taken in ρ before p's turn, by some w with Y_w = h. Then:
    - w ≠ x, by (Ψ1);
    - if w = z, h = Y_z, which (D2) excludes;
    - if w = y_i, h is taken by x or y_{i−1};
    - if w = d, h = Y_d is taken by z ≺ p;
    - if w is in the prefix, h is taken there;
    - otherwise w ≺ p takes Y_w = h by induction.

*Upgrades.* x and z hold their tops and need nothing. y_i needs only chain picks, which are picks of agents frozen in
P. d needs only a_d = Y_d, which is in NA(P), since z needs it. Everyone else keeps its pick and its needs. So
NA(P″) ⊆ NA(P), and ρ's upgrades replay validly. No upgraded agent is x, z, d or on the chain:
- the chain agents and z are frozen in P, hence never upgraded;
- d holds its top, so it has no needs;
- the upgrade goods are not g_k or b_d, which lie in J(P) ∪ {Y_x}.

*Counting.*
- **Junk:** J(P″) = (J(P) ∪ {Y_x, Y_z}) ∖ {g_k, b_d}. Here Y_x, Y_z ∉ J(P), and g_k ≠ b_d each lie in J(P) ∪ {Y_x}.
  So |J(P″)| = |J(P)|.
- **y_k** (frozen in P) holds g_k, which nobody needs:
  - off-chain agents other than d and z keep their needs, which exclude g_k by (I2) or (Ψ1);
  - d needs only Y_d, and z and x hold their tops;
  - chain agents need only chain picks.

  So y_k gains a slot: **+1**.
- **d** was frozen in P, since z needed Y_d. In P″ it holds b_d, which nobody needs, by the same argument: b_d is junk
  in P or Y_x, and it is not a chain pick. **+1**.
- **x** had one slot (Ψ1), and may lose it (y₀ may need a_x): **−1** at most.
- **z** was frozen in P and is frozen in P″ (d needs Y_d): no change.
- **Everyone else** keeps its base, and NA(P″) ⊆ NA(P), so no one else loses a slot. y₀, …, y_{k−1} had none.

So S(P″) ≥ S(P) + 1 and ω(P″) ≤ ω(P) − 1. ∎

**Checked** (`k4/one4_psi_d.py`; logs `results/k4_one4_psi_d_n3.log`, `results/k4_one4_psi_d_n4.log`). For each run
left after §2–§4 and §7–§8, and every agent as x, the script:
- checks (Ψ1), (Ψ2) and (D1)–(D3) for every pair (z, d);
- searches for an (Rᵈ) order;
- simulates ρ′ and checks the stated picks;
- replays the upgrades and checks ω(P″) ≤ ω(P) − 1, before and after envy-free upgrades.

There were **0 proof-step failures**. At n = 4, Ψᵈ applies to all 160 G2 runs (154 key-only, 6 with a B₄ʷ step), so
**no G2 run is left**. At n = 3 none of the 12 runs left qualifies.

**Recount at n = 4** (29,901 uncovered runs):
- (a) written moves: 28,285 + 160 = **28,445 (95.1%)**;
- (b) a B₄ʷ first-insertion step and no written move: 662 − 6 = 656;
- (c) only Lemma X's step verified: 954 − 154 = **800 (2.7%)**, all in the q-frozen classes. That is 486 with
  (i)/(ii) of B₄ʷ failing and 314 with no chain to r.

(a) and (b) together reach 29,101 (97.3%). Every run left, in (b) or (c), has q frozen. In all of them but 10, Ψ fails
at (Ψ1) or (Ψ2) for every x (`results/k4_one4_psi_d_n4.log`).

## 10. Lemma Δ: an agent with no pick takes a displaced top (2026-11-29; written proof, not yet refereed)

In 372 of the 486 key-only runs with q frozen and (i)/(ii) of B₄ʷ failing, the first-insertion change that lowers the
key is a single swap in one block:
- an agent u that ended Phase 1 with *no pick* (every good of u was taken before its turn) is processed early and takes
  a good Y_d;
- the agent d that held Y_d as its top falls to its second good, which is junk.

u had two slots and loses both, d gains one, and every holder of a u-good that only u needed becomes free. So ω drops.

Smallest case: n = 4, m = 6, sets [[0,1,5],[1,4,5],[2,3,4,5],[2,3,4]], vals [[2,4,3],[2,4,3],[3,5,6,7],[2,3,4]] (q = agent 2),
one block, order (3, 2, 0, 1).
- Picks: 3 → 4, q → 5, 0 → 1, and agent 1 gets nothing. Junk {0, 2, 3}. Agents 0, q and 3 are frozen (agent 1 needs all
  of its goods), and ω = 3 − 2 = 1.
- Inserting 0 first gives 0 → 1, 1 → 4 (its top, taken from d = 3), q → 5, 3 → 3 (junk). Junk {0, 2}; 0, q and 3 are
  free, 1 is frozen, and ω = −1.

**Lemma Δ.** Let P be the state after a run ρ of Phase 1 and envy-free upgrades. Suppose:
- **(Δ1)** u ∉ U has no pick in P.
- **(Δ2)** d ∉ U holds its top, Y_d = a_d; Y_d is a good of u; and d's second good b_d is junk in P.
- **(Δ3)** F ≥ 1, where F is the number of agents h ∉ U ∪ {u, d} such that:
  - Y_h is a good of u that u does not rank above Y_d;
  - in P no agent other than u needs Y_h.
- **(RΔ)** some run ρ′ of Phase 1 has picks Y′ with Y′_u = Y_d, Y′_d = b_d, and Y′_p = Y_p for every other agent p.

Then replaying ρ's upgrades after ρ′ gives a state P″ with ω(P″) ≤ ω(P) − F. Further envy-free upgrades never raise ω.

*Proof. Upgrades.* Compare needs.
- In P, u (no pick, not upgraded) needs every good of R_u, so R_u ⊆ NA(P).
- In P″, u needs only the goods it ranks above Y_d, a subset of R_u.
- d needs only a_d = Y_d ∈ R_u, since b_d is its second good.
- Every other agent keeps its pick and its needs.

So NA(P″) ⊆ NA(P). ρ's upgrades then replay validly:
- the upgraded agents are not u or d, and they keep their picks;
- their second goods lie in J₀ and are not b_d, which is in J(P);
- NA only shrinks.

*Counting.*
- **Junk:** J(P″) = J(P) ∖ {b_d}, since u now holds d's old pick and d holds the junk good b_d. So
  |J(P″)| = |J(P)| − 1.
- **u** had no pick, was not upgraded, and was not frozen (it holds nothing), so it had 2 slots. In P″ it holds Y_d,
  which d needs: frozen, **−2**.
- **d** was frozen in P (u needed Y_d). In P″ it holds b_d, which nobody needs:
  - every agent other than u and d keeps its needs, which exclude junk goods (I2);
  - u needs only goods of R_u, and b_d ∉ R_u: u got nothing in ρ, so every good of R_u was picked in Phase 1, while
    b_d is junk;
  - d does not need its own pick.

  So d is free: **+1**.
- **Each of the F agents h** was frozen in P, since u needed Y_h. In P″, u does not need Y_h (it does not rank it
  above Y_d), nobody else does (Δ3), and h keeps its pick. So h is free: **+1** each.
- **Everyone else** keeps its base. NA(P″) ⊆ NA(P), so no one else loses a slot.

So S(P″) ≥ S(P) − 2 + 1 + F, and ω(P″) = |J(P)| − 1 − S(P″) ≤ ω(P) − F. ∎

(RΔ) is a hypothesis: it asks for a run with the stated picks and says nothing about how to find it. In the data, the
run inserts first an agent z that holds one of u's goods as its top (z keeps it), so u loses a good at once and takes
its P-step before d.

**Checked** (`k4/one4_delta.py`; logs `results/k4_one4_delta_n3.log`, `results/k4_one4_delta_n4.log`). For each run left
after §2–§4 and §7–§9, the script:
- checks (Δ1)–(Δ3) for every pair (u, d);
- searches for a legal run with the picks Y′, by depth-first search over P-step and insertion choices, pruning as
  soon as a pick differs from Y′;
- replays the upgrades and checks ω(P″) ≤ ω(P) − F, before and after envy-free upgrades.

There were **0 proof-step failures**. At n = 4, Lemma Δ applies to 372 runs, all key-only with (i)/(ii) of B₄ʷ failing
(F = 1 in 220, F = 2 in 152). At n = 3 it applies to none of the 12 runs left.

**Recount at n = 4** (29,901 uncovered runs):
- (a) written moves: 28,445 + 372 = **28,817 (96.4%)**;
- (b) a B₄ʷ first-insertion step and no written move: 656;
- (c) only Lemma X's step verified: 800 − 372 = **428 (1.4%)**. That is 114 with (i)/(ii) failing and 314 with no
  chain to r.

(a) and (b) together reach 29,473 (98.6%).

## 11. Lemma Ψᶠ: the fall chain whose last agent is free, across blocks (2026-11-29; written proof, not yet refereed)

**Chains across blocks.** Under the realization (R) or (R\*) of §7, (Ψ2)'s "every y_i lies in β" can be weakened to
"no y_i is processed before β". §7's picks argument uses β only in its first step: x, inserted at β's start, takes a_x.
That step needs only that a_x = Y_{y₀} is not a prefix pick, which holds when y₀ is not processed before β. After x,
each y_i has lost its pick, so its step is a P-step whatever its block. The counts of Ψ, Ψ⁺⁺, Ψ⁺, Ψ⁰ and Ψ_q never use
blocks. So Lemmas Ψᴿ and Ψ⁰ hold with this weaker (Ψ2), and `k4/one4_psi_r.py` now checks that form.

**The free last agent.** In many of the 428 key-only runs left after Lemma Δ, the working first insertion is a plain
fall chain from x = z ≠ q:
- z takes its top;
- the holder of that top falls to the next agent's pick;
- that agent falls to junk.

Lemma Ψ fails there only because the last chain agent y_k was *free* in P, while (Ψ2) asks every chain agent to be
frozen. Upgrading y_k then costs y_k's slot, so with (Ψ3) and (Ψ4) alone the count is even. The compensation (C)
supplies the missing slot.

Smallest case: n = 4, m = 7, sets [[0,2,5],[1,5,6],[2,3,4,6],[3,4,6]], vals [[2,3,4],[2,4,3],[7,3,5,6],[2,3,4]] (q = agent 2),
one block, order (3, 1, 2, 0).
- Picks: 3 → 6, 1 → 5, q → 2, 0 → 0. Junk {1, 3, 4}. Agents 1 and q are frozen, because agent 0 needs both 5 and 2.
  ω = 1.
- With x = 0, the fall chain is y₀ = 1 (to 6) and y₁ = 3 (to junk 4). Agent 3 is free in P.
- (C) holds through h = q: x needs 2 = Y_q, and nobody else does.

**Lemma Ψᶠ.** Let P, x and the fall chain y₀, …, y_k be as in Lemma Ψ. Assume:
- (Ψ1);
- (Ψ2) in the weak form above, except that y_k may be free in P. So:
  - no y_i is processed before β;
  - no y_i is upgraded;
  - the chain never returns and never reaches x;
  - y₀, …, y_{k−1} are frozen in P.
- (Ψ3) and (Ψ4);
- either (C), or k ≥ 1 and **(X)**: in P no agent other than x and the y_i needs a_x, and no y_i with i < k ranks a_x
  above g_i;
- the realization (R\*) of §7.

Then the run ρ′ of §7, ρ's upgrades, and y_k's upgrade with {g_k, c} reach P″ with ω(P″) ≤ ω(P) − 1. Further
envy-free upgrades never raise ω.

*Proof.* The picks are §7's: its argument does not use that the y_i are frozen. Then:
- *NA only shrinks.* x needs nothing. y_i (i < k) needs only goods in {Y_{y₀}, …, Y_{y_i}}, which are picks of the
  frozen y₀, …, y_{k−1}, so they lie in NA(P). y_k is upgraded and needs nothing. Everyone else keeps its pick and its
  needs. So NA(P″) ⊆ NA(P), and ρ's upgrades and y_k's upgrade are valid as in Lemma Ψ.
- *Junk:* |J(P″)| = |J(P)| − 1, as in Lemma Ψ.
- *y_k* had at most one slot in P and has none in P″ (upgraded): **−1** at most.
- *k ≥ 1:*
  - y_{k−1} was frozen in P. In P″ it holds Y_{y_k}, which nobody needs:
    - y_k is upgraded;
    - no y_j with j < k − 1 ranks Y_{y_k} above g_j;
    - by (Ψ4), no other agent does.

    So it gains: **+1**.
  - x may lose its slot: **−1** at most.
- *k = 0:* x holds a_x = Y_{y₀}. y₀ is upgraded, and (Ψ4) says no other agent needs a_x. So x keeps its slot.
- *Under (X), x keeps its slot*: off-chain agents do not need a_x, the y_i with i < k do not rank it above their new
  goods, and y_k is upgraded.
- *Under (C), h* gains one, as in Lemma Ω⁺: **+1**.
- *Everyone else* keeps its base. NA(P″) ⊆ NA(P), so no one else loses a slot.

Adding up the slot changes:
- with (C) and k ≥ 1: −1 + 1 − 1 + 1 = 0;
- with (C) and k = 0: −1 + 0 + 1 = 0;
- with (X) and k ≥ 1: −1 + 1 + 0 = 0.

So S(P″) ≥ S(P) and ω(P″) ≤ ω(P) − 1. ∎

With neither (C) nor (X), the count can come out even. For k ≥ 1, y_k's lost slot is balanced by y_{k−1}'s gain, but
x may lose its slot. For k = 0, y₀'s lost slot is not balanced at all.

**Lemma Ψᵘ under (R\*).** Lemma Ψᵘ (§4) holds with (R) weakened to (R\*): some legal order of the other agents in which
z comes before p whenever p ranks Y_z above Y_p. Ψᵘ's picks argument goes through along that order:
- for every p ≠ u, each good h that p ranks above Y_p was taken in ρ by some w with Y_w = h, and:
  - w ≠ x: only u ranks Y_x above its pick;
  - w ≠ u: no agent other than u ranks Y_u above its pick;
  - if w is a chain agent, h is taken by x or by the chain;
  - otherwise w precedes p;
- u takes its top Y_x, which no one else takes. The y_i take chain picks and the junk g_k ≠ Y_x, and every other agent
  takes its own pick.

The count is unchanged. `k4/one4_psi_u.py` now tries (R\*) when (R) fails.

**Checked** (`k4/one4_psi_r.py`, `k4/one4_psi_u.py`, `k4/one4_coverage.py`; logs `results/k4_one4_psi_r_n4.log`,
`results/k4_one4_psi_u_n4.log`, `results/k4_one4_coverage_n4.log`). There were 0 proof-step failures.
- On the 428 key-only runs left after Lemma Δ:
  - the weak (Ψ2) with Ψᶠ covers 312: 94 with (i)/(ii) failing and 218 with no chain to r;
  - Ψᵘ under (R\*) covers 48 more.
- Over all n = 4 runs they also cover 584 of the 656 runs that had only a B₄ʷ step.

**Recount at n = 4** (`results/k4_one4_coverage_n4.log`; 29,901 uncovered runs):
- (a) written moves: **29,761 (99.5%)**;
- (b) a B₄ʷ first-insertion step and no written move: 72, all with q frozen and no chain to r;
- (c) only Lemma X's step verified: **68**. That is 20 with (i)/(ii) failing and 48 with no chain to r.

(a) and (b) together reach 29,833 (99.8%). Of the 68 key-only runs, 40 lower the key by unfreezing q while ω stays
equal. The rest have a free chain agent before the last. The 40 unfreezing runs look like the Ψ_q-type variants of Ψᵘ
and Ψᶠ: y_k = q, or the chain passes through q, with no upgrade of y_k.

At n = 3: 2,122 of 2,134 (99.4%), unchanged (`results/k4_one4_coverage_n3.log`). The 12 left are the q-flat runs of §5,
which have B₄ʷ steps.

## 12. Coverage of the written moves at n ≤ 5 (2026-11-29, computational)

`k4/one4_coverage.py` takes every uncovered run (one 4-good agent, LB's P-step key, every insertion sequence; k4/c4check.c
-X -Y, classes 1–5, deduplicated as in `k4/one4_residual.py`). It records the first written move whose hypotheses hold:
- refereed: Ω or Ψ, with Ω_q and Ψ_q, any x;
- Ω⁺, Ψ⁺ or Ψ⁺⁺;
- Ψᵘ;
- Ψᴿ with its variants, Ψ⁰ and Ψᶠ;
- Ψᵈ;
- Δ.

Each checker verifies its own proof steps: the realized picks, the replayed upgrades, and the ω drop. No B₄ʷ or
first-insertion search is made here.

| n | uncovered runs | refereed moves | all written moves | proof-step failures | log |
|---|---|---|---|---|---|
| 3 | 2,134 | 1,916 (89.8%) | 2,122 (99.4%); with §13: **2,134 (100%)** | 0 | `results/k4_one4_coverage_n3.log` |
| 4 | 29,901 | 24,058 (80.5%) | 29,761 (99.5%); with §13: **29,873 (99.9%)** | 0 | `results/k4_one4_coverage_n4_sec11.log`, `results/k4_one4_coverage_n4.log` |
| 5 | 732,666 | 589,765 (80.5%) | 710,877 (97.0%); with §13: **712,237 (97.2%)** | 0 | `results/k4_one4_coverage_n5.log`, `results/k4_one4_coverage_n5_sec13.log` |

The n = 5 runs come from the 1,735 certified n = 5 cores with one 4-good agent (`results/k4_certs_5_n4_1.json.gz`). No
class reached the 100,000-line cap of k4/c4check.c. With the catalogue through §10 only, n = 5 was at 693,439 (94.6%)
(`results/k4_one4_coverage_n5_sec10.log`). §11's relaxations take 17,438 more.

**What is left at n = 5** (after §13): 20,429 runs (2.8%):

| class | runs |
|---|---|
| (Tb) | 3,423 |
| G2 | 3,766 |
| q frozen, (i)/(ii) of B₄ʷ failing | 9,684 |
| q frozen, no chain to r | 3,556 |

The checker scripts are extended section by section, and the per-lemma logs (`results/k4_one4_psi_r_n*.log`,
`results/k4_one4_psi_u_n*.log`) are regenerated with each extension. The counts quoted in the ledger rows are as of each
row's date. Earlier versions of the logs are in git history.

(Tc) is fully covered. The smallest run with no written move in each class is printed at the end of the log. For
example, the (Tb) one is n = 5, m = 8, sets [[0,2,3],[1,3,6,7],[2,5,7],[4,5,6],[4,6,7]],
vals [[2,3,4],[2,8,3,4],[2,4,3],[3,4,2],[4,2,3]], order (0, 1, 2, 4, 3).

**What this shows and does not show.** The written lemmas are general statements, proved for every n. Their
hypotheses are checked run by run, and so is the realization hypothesis of each one. The coverage numbers are
evidence that the catalogue nearly closes the gap at n ≤ 5; they are not a proof of Lemma X. A proof still needs
two things:
- moves for the runs left;
- an argument that every uncovered run, for every n, satisfies some move's hypotheses.

The second is the main open problem. The share covered does not fall much from n = 4 to n = 5 (99.5% → 97.0%), so the
catalogue seems to be converging, not growing a new tail at each n.

## 13. Variants Ψᵘ_q and Ψᶠ_q: q unfreezes with ω not rising (2026-11-29; written proofs, not yet refereed)

In 40 of the 68 key-only n = 4 runs of §11, the working first insertion keeps ω and unfreezes q. These are the Ψ_q-type
variants of Ψᵘ and Ψᶠ: the agent that gains a slot from the move is q, so key(τ) = (ω, q frozen, −pos(q)) drops in its
second component.

**Variant Ψᵘ_q.** Assume Lemma Ψᵘ's hypotheses (§4, with (R) or (R\*) as in §11) except (Ψ3) and (Ψ4), and assume y_k = q.
Do not upgrade y_k. Then ω(P″) ≤ ω(P), and q, frozen in P, is free in P″.

*Proof.* The picks and the replay of ρ's upgrades except u's are Lemma Ψᵘ's; NA(P″) ⊆ NA(P) as there. Counting:
- *Junk:* J(P″) = (J(P) ∪ {g_u, Y_u}) ∖ {g_k}, since u's base returns and y_k takes the junk g_k. So the junk count
  rises by 1.
- *u* had no slot (upgraded). It now holds Y_x, which nobody needs (Lemma Ψᵘ): **+1**.
- *q = y_k* was frozen (Ψ2) and now holds g_k, which nobody needs:
  - g_k is junk in P, so no other agent needs it (I2);
  - the chain agents need only chain picks;
  - x and u hold their tops.

  **+1**, and q is free.
- *x* may lose its slot: **−1** at most.
- *The other chain agents* were frozen and cannot lose. Since NA(P″) ⊆ NA(P), nobody else loses a slot.

So S(P″) ≥ S(P) + 1 and ω(P″) ≤ ω(P). Envy-free upgrades never raise ω and never freeze an agent, since NA only
shrinks. So key(P′) < key(P). ∎

**Variant Ψᶠ_q.** Assume Lemma Ψᶠ's hypotheses (§11) with (C) and (X) replaced by: k ≥ 1 and y_{k−1} = q. Then
ω(P″) ≤ ω(P), and q, frozen in P, is free in P″.

*Proof.* Lemma Ψᶠ's picks, upgrades and NA(P″) ⊆ NA(P) stand. Counting:
- the junk count falls by 1 (y_k's upgrade);
- y_k: −1 at most;
- y_{k−1} = q: it holds Y_{y_k}, which nobody needs (y_k is upgraded, (Ψ4), and no earlier chain agent ranks it above
  its new good): **+1**, and q is free;
- x: −1 at most;
- nobody else loses.

So S(P″) ≥ S(P) − 1 and ω(P″) ≤ ω(P), and key(P′) < key(P) as before. ∎

**Checked** (`k4/one4_psi_u.py`, `k4/one4_psi_r.py`, `k4/one4_coverage.py`; 0 proof-step failures). At n = 4 the two
variants cover 40 of the 68 key-only runs: 16 by Ψᵘ_q and 24 by Ψᶠ_q. They also cover the 72 runs that had only a B₄ʷ
step.

**At n = 3, every uncovered run now has a written move** (`results/k4_one4_coverage_n3.log`, 2,134 of 2,134). The 12 q-flat
runs of §3 and §5, which earlier needed a B₄ʷ re-rooting, are instances of Ψᶠ_q.
- Smallest case: n = 3, m = 6, sets [[0,2,4,5],[1,3,5],[3,4,5]], vals [[3,5,7,6],[2,3,4],[3,4,2]], order (0, 2, 1).
- Take x = 2. The fall chain is y₀ = q (to 5) and y₁ = 1 (to Y_x = 3), where y₁ is free in P.
- The run (2, q, 1), with agent 1 upgraded to {3, 1}, gives ω 2 → 1 and q free.

**Recount at n = 4** (`results/k4_one4_coverage_n4.log`): written moves cover **29,873 of 29,901 (99.9%)**. The 28
runs left are all key-only (8 with (i)/(ii) failing and 20 with no chain to r), and no run is left whose only move is a
B₄ʷ step.

## 14. Toward exhaustiveness: the entry lemma (2026-11-29; written proof, not yet refereed)

The catalogue of §2–§13 proves Lemma X run by run. A proof for every n needs the converse: every uncovered run satisfies
the hypotheses of some move. This section proves the first step of that, the existence of a starting agent.

**Lemma (entry).** Let P be the state after a run ρ of Phase 1 and envy-free upgrades. Suppose:
- the instance has at most one 4-good agent q;
- ω(P) ≥ 1;
- none of Theorems A₄ and A₄ᵀ (`k4/c4.md` §3–§4b) applies to P.

Then F ≠ ∅, and every need chain from a frozen agent ends at a terminal t (free, not upgraded) with N_t ≠ ∅. So, for
every such t, either:
- **(e1)** t has no pick, which is the setting of (Δ1) with u = t; or
- **(e2)** t holds a good Y_t below its top, and no agent outside U ranks Y_t above its Phase 1 pick. If no upgraded
  agent does either, this is (Ψ1) for x = t. Otherwise every agent ranking Y_t above its pick is upgraded, which is the
  setting of (Ψᵘ1).

*Proof.* *F ≠ ∅.* Suppose F = ∅.
- If q is not exposed, then no 4-good agent is exposed, and Theorem A₄ says r is a valid owner except in LB⁺'s bad
  case. That case needs k* ∈ F, by its condition (1).
- If q is exposed, then q ∉ F = ∅, so q ∈ T, and q is the only exposed 4-good agent. Theorem A₄ᵀ says r is a valid
  owner except in (Tc) or (Tb). (Tc) needs ℓ_q ∈ E_r ∩ F, and (Tb) needs k* ∈ E_r ∩ F.

Either way a theorem applies, against the hypothesis. So F ≠ ∅.

*The chain ends.* Take x ∈ F. By (A4) of `k4/c4.md` §1 there is a need chain x = x₀, x₁, …, x_s with x_s ∈ T and
Y_{x_{s−1}} ∈ N_{x_s}. So t := x_s needs a good, N_t ≠ ∅. If t has a pick, the goods of N_t are ranked above it, so
Y_t is below t's top. Since t ∈ T, Y_t ∉ NA, which means no agent outside U ranks Y_t above its pick. ∎

So every uncovered run has an entry: a terminal that needs something. Theorems B₄, B₄ʷ and A₄⁺ are not used. The
uncovered runs of the data are those where none of the five theorems applies, so the lemma covers them a fortiori.

**Checked** (`k4/one4_entry.py`; logs `results/k4_one4_entry_n3.log`, `results/k4_one4_entry_n4.log`, and n = 5 in
`results/k4_one4_entry_n5.log`). In every uncovered run:
- F ≠ ∅;
- every frozen agent has a need chain to a terminal;
- every chain end needs a good.

There were 0 violations: 2,134 runs at n = 3, 29,901 at n = 4, and **all 732,666 at n = 5**. By kind of entry at n = 4:
- (e2) with (Ψ1): 28,961 runs;
- (e2) with upgraded grabbers only: 560;
- (e1): 380.

At n = 4 each run had entries of one kind only; Lemma Δ handles 372 of the 380 (e1) runs, and Ψᵘ or Ψᵘ_q handles many of
the upgraded-grabber ones (§12). At n = 5:
- (e2) with (Ψ1) only: 692,174 runs;
- upgraded grabbers only: 10,808;
- (e1) only: 26,126;
- entries of two kinds: 3,558.

**What the lemma leaves open.** From the entry t, the remaining case analysis has two steps:
1. The fall chain from x = t must satisfy (Ψ2) in the weak form of §11. The ways this fails, as seen in the checkers'
   failure messages (not yet tallied by entry):
   - a chain agent is upgraded;
   - the chain returns to an earlier agent;
   - the chain reaches a good that is an upgraded agent's second good;
   - a chain agent before the last is free.
2. One of the count hypotheses of §2–§13 must hold. The 28 runs left at n = 4 and 20,429 at n = 5 are exactly where
   both steps fail for every entry.

Proving that step 1 or step 2 succeeds for some entry, or for some agent on the way, is the exhaustiveness problem in
its sharpest form.

## 15. One quantity and one move: the frozen count and the entry move (2026-11-29)

**The frozen-count identity (proved).** For every state P (a run of Phase 1 followed by envy-free upgrades),
ω(P) = m − 2n + |F(P)|, and |F(P)| = |NA(P)|.

*Proof.* Let p₀ be the number of agents with no pick. Such agents are not upgraded, since an upgrade needs a pick, and
are not frozen, since they hold nothing. So they are terminals with cap 2.
- An upgraded agent holds two goods, and every other agent with a pick holds one. So
  |J| = m − (n − p₀) − |U|.
- S = (|T| − p₀) + 2p₀ = |T| + p₀.

Hence ω = |J| − S = m − n − |U| − |T| = m − 2n + |F|, using n = |U| + |T| + |F|.

For |F| = |NA|: every good of NA is the pick of an agent outside U.
- Junk goods are in no N_i by (I2).
- An upgraded agent's goods were not in NA when its base was formed, and NA only shrinks.

So NA consists of picks of non-upgraded agents, whose holders are frozen by definition, and every frozen agent's pick
is in NA. ∎

So m − 2n is fixed by the instance, and **lowering ω means lowering the number of frozen agents**, equivalently the
number of needed goods. key(τ) orders runs by (|NA|, q frozen, −pos(q)).

Every count argument of §2–§13 is an instance of one bookkeeping rule: |NA(P′)| = |NA(P)| − (released) + (new), where:
- a good is *released* if it is needed in P but not in P′ (for example, its only needers rose to it or above, or were
  upgraded);
- a good is *new* if it is needed in P′ but not in P (for example, the old pick of a falling agent that was free in P).

For instance, Lemma Ψ's count is:
- y_k's upgrade releases Y_{y_k}, which by (Ψ4) only y_k needs after the fall;
- nothing is new, because the chain agents were frozen, so their picks were already needed, and g_k is junk;
- so |NA| falls by 1.

Ψᶠ's free y_k is exactly one new good (its old pick), paid for by a release under (C) or (X).

**The entry move (computational).** In Ψ's move, x is inserted at the start of its block. §14's entry t is the natural
choice of x. The move is:
1. ρ's earlier blocks as in ρ;
2. then t;
3. then the other agents in ρ's order, an agent that has lost a good first (a P-step), otherwise the next one;
4. then envy-free upgrades to a fixpoint.

`k4/one4_entry_move.py` (logs `results/k4_one4_entry_move_n3.log`, `results/k4_one4_entry_move_n4.log`) tries every
entry t of every uncovered run. The identity has 0 failures, and the move lowers key(τ) for some entry in:
- **every one of the 2,134 uncovered runs at n = 3**;
- **29,837 of the 29,901 at n = 4 (99.8%)**;
- **732,376 of the 732,666 at n = 5 (99.96%)** (`results/k4_one4_entry_move_n5.log`).

This one move does more than the whole catalogue of §2–§13, which covers 97.2% at n = 5.

The 64 exceptions at n = 4 are G2 runs whose only entry is q. In them, inserting first a frozen agent that holds its top
lowers the key instead. The 290 exceptions at n = 5 are:
- (Tb): 80;
- G2 with q the only entry: 128;
- q frozen: 82.

**A canonical choice.** Take t = the entry processed last in ρ. When r needs a good, this is r itself.
- At n = 4 it works in every run where some entry works (29,837).
- On a random sample of 300 n = 5 cores (93,635 runs) it works in all but 80. In 12 of those 80, the first entry works
  instead, and in the other 68 no entry works.
- In most runs there is exactly one entry.

So the main case of the target is: **insert r at the start of the last block B\* when r needs a good**. When r needs
nothing, insert the last needy terminal.

**The target, stated precisely (open, not claimed).** *Entry-move lemma:* if a run is uncovered, then inserting some
entry t at its block's start lowers key(τ), or (in the exception shape) inserting some frozen agent that holds its
top does.

With §14 this would prove Lemma X, hence C₄¹∃ and TARGET₄¹. In the language above, it asks: when t takes its top, the
goods only t needed are released, and the fall cascade it starts must create fewer new needed goods than it releases.
Every lemma of §2–§13 proves this for one shape of cascade. A general proof must bound the new goods of an arbitrary
cascade. That is the remaining mathematical step.

**Structure of the cascade (one-swap property of serial dictatorship).** Suppose the agents after t keep ρ's relative
order, which is the case (R). Then before each agent's turn, the goods available in ρ′ differ from those in ρ by:
- one missing good, before t's old position;
- one missing and one extra good, after it.

Induction:
- If an agent's ρ-pick is the missing good, it takes another good: it *falls*, and the good it takes becomes missing
  (or closes the difference if it is the extra one).
- If it ranks the extra good above its ρ-pick, it takes the extra good: it *rises*, and its ρ-pick becomes the extra
  good.
- Otherwise it keeps its pick.

The fall chain of Lemma Ψ is the part before t's old position. The grabber of Ψᵘ is the first riser. So with (R), the
cascade is a single alternating sequence of fallers and risers, and the released/new count has to be bounded along that
one sequence.

When (R) fails, an agent's P-step comes earlier than in ρ, as in Ψᵈ and Δ. That reorders the run and needs a separate
argument.

## 16. Monotonicity of the entry move, and an iterated-move route to C₄¹∃ (2026-11-29; evidence and plan)

Lemma X asks one move to lower key(τ). For C₄¹∃, a weaker statement is enough: repeated moves must reach a covered
run. `k4/one4_entry_mono.py` (logs `results/k4_one4_entry_mono_n3.log`, `results/k4_one4_entry_mono_n4.log`, and n = 5 in
`results/k4_one4_entry_mono_n5.log`) records ω′ − ω for the entry move of §15, for the last-processed entry and for the
best one:

| n | uncovered runs | last entry: ω falls | last entry: ω unchanged | last entry: ω rises |
|---|---|---|---|---|
| 3 | 2,134 | 2,090 | 44 | **0** |
| 4 | 29,901 | 29,297 | 604 | **0** |
| 5 | 732,666 | 725,265 | 7,268 | **133** |

So the last-entry move never raised ω at n ≤ 4, but **it does at n = 5**. In 62 of the 133 runs, every entry raises ω
(`attempts/k4-entry-move-monotone.md`, smallest case there: n = 5, m = 8). So the iterated route below, in the form
stated, is **refuted**. It is kept here as a record. Every agent that needs a good in an uncovered run is a terminal
(§14). So a proof that:
- (a) the last-entry move never raises ω; and
- (b) when it keeps ω, some secondary potential strictly drops or the run becomes covered;

would give C₄¹∃ by iteration, without needing one move to lower the key. (a) is false at n = 5 for the last entry and
for every entry. A version with another move or potential would be needed.

**Where (a) stands.** For the Ψ-chain realization of the move (x = t, with (Ψ1), and the chain agents y₀, …, y_{k−1}
frozen), the frozen count of §15 gives, before upgrades:

Δ#F = [y_k free in P] − #(goods that, in P, only t needs, and that no chain agent needs after the move).

So (a) can fail only when the last chain agent is free while t has no such private need. Upgrades only lower #F: an
envy-free upgrade of k releases the goods only k needs. Ruling out that one configuration for the last entry, and
handling cascades that are not a single chain (`attempts/k4-entry-move-R-only.md`), is the open step.

## 17. A second route: runs with q inserted first (2026-11-29; structure lemma proved, rest open)

Lemma X compares runs. C₄¹∃ needs only one covered run per profile, so one may fix the first insertion to be q and
ask which states remain uncovered. `k4/c4one.md` §3 recorded that with q first, G2, (Tc) and the failures of B₄ʷ's
(i)/(ii) never occur at n ≤ 5, and that every remaining run had a repair. Three of these facts have short proofs.

**Lemma (q-first structure).** Let P come from a run of Phase 1 whose first insertion is the 4-good agent q, followed by
envy-free upgrades, with ω ≥ 1 and q the only 4-good agent. Then q leads block 0, holds its top a_q, and:
- **(a)** (Tc) of Theorem A₄ᵀ does not hold;
- **(b)** G2 does not occur: there is no LB⁺ bad case with r = q;
- **(c)** if q is frozen, exposed, and has a need chain to r, then all hypotheses of Theorem B₄ʷ hold, so q is a valid
  owner after the rotation.

*Proof.*
- (a) (Tc) needs ℓ_q ∈ F. But ℓ_q = q, and in Theorem A₄ᵀ q ∈ T.
- (b) Suppose r = q. Every agent processed after r is upgraded (A2), and every agent other than q is processed after
  q. So U = N ∖ {q}. Upgraded agents need nothing, and q holds its top, so NA = ∅ and F = ∅. LB⁺'s bad case needs
  k* ∈ F, so it cannot hold.
- (c) The need chain lies in one block (B2) and ends at r ∈ B\*, so q ∈ B\*. B\* is the last block (A2), so block 0 is
  the only block and k\* = q. Now check B₄ʷ's conditions:
  - Condition (ii) holds since k* = w = q.
  - By Lemma E(i) of `k4/c4.md`, every exposed 3-good agent leads its block. The only leader is q, so E_r ∖ {q} = ∅,
    and condition (i) holds trivially.
  - Finally r ≠ q, since q ∈ F and r ∈ T. So r is 3-good and cannot be a 4-good agent exposed after the rotation.
  - Theorem B₄ʷ then applies. ∎

**The reduction.** With one 4-good agent, the runs the theorems leave open are those of K4.C4.GAP (ledger;
`k4/c4.md` §6.2). By the lemma, an uncovered q-first run lies in one of two classes:
- (Tb), where q is a free exposed agent;
- "q frozen and exposed with no need chain to r" (G1F_nochain).

So C₄¹∃ follows from two statements about single states, with no comparison of runs:
- **(Q-Tb)** In (Tb) with q first, some owner satisfies the count of Theorem A₄⁺ (`k4/c4one.md` §5). On the data,
  owner q always does.
- **(Q-NC)** In G1F_nochain with q first, for some choice of the rest of the insertion sequence, some valid completion
  exists.

**Data** (`k4/one4_qfirst.py`; logs `results/k4_one4_qfirst_n3.log`, `results/k4_one4_qfirst_n4.log`, and n = 5 in
`results/k4_one4_qfirst_n5.log`). Take q first, every order of the rest, and the theorems with A₄⁺(o).
- The only class left uncovered is G1F_nochain: 120 runs at n = 3, 4,368 at n = 4, and 116,526 at n = 5 (distinct
  KCASE lines).
- (Tb) never appears: A₄⁺(o) covers all of it, so (Q-Tb) holds on the data, case by case.
- For G1F_nochain, `k4/c4one_run.py` (`results/k4_c4one_classes.log`) found a repair in every q-first run at n ≤ 5:

| repair | n = 4 runs (of 14,812) | n = 5 runs (of 626,364) |
|---|---|---|
| rotate q along a need chain to a terminal t, then owner q | 12,628 | 568,488 |
| owner t | 10,700 | 506,248 |
| any other owner | 11,772 | 539,756 |
| `lb4.c`'s single-rotation search | 14,536 | 625,936 |

  The counts are not exclusive.

**What this route needs.** A theorem like B₄ʷ for need chains that end at a terminal t ≠ r ("B₄ʷ(t)"), and owner-t
and other-owner theorems, together covering G1F_nochain with q first. Each is a statement about one state. Unlike the
moves of §2–§13, none needs a realization hypothesis.

## 18. One repair for the q-first gap: rotate q to a chain end (2026-11-29; evidence, brute force)

§17 left one class open: q-first runs with q frozen and exposed and no need chain to r. `k4/one4_qfirst_repair.py`
tries, for each such run, the **rotation of q to a chain end**:
- take a need chain q = x₀ → … → x_s = t ending at a terminal t;
- each x_i takes Y_{x_{i−1}};
- q takes a base O ⊆ R_q ∩ (J ∪ {Y_t}) with |O| ≥ 2, the largest first;
- q is the owner.

It also tries the current state with owner t or another terminal. Completions are found by brute force
(`k3algo.raw_efx0`).

| n | uncovered q-first runs | rotation of q works (O = all / O a proper subset) | neither rotation nor a terminal owner |
|---|---|---|---|
| 3 | 120 | 108 / 12 | 0 |
| 4 | 4,368 | 3,636 / 732 | 0 |
| 5 (300 random cores) | 25,216 | 20,296 / 4,904 | **16** |

Logs: `results/k4_one4_qfirst_repair_n3.log`, `results/k4_one4_qfirst_repair_n4.log`,
`results/k4_one4_qfirst_repair_n5_sample300.log`.

**At n ≤ 4, this one repair covers every uncovered q-first run.** With §17 that gives C₄¹∃ at n ≤ 4 through one
static construction. At n = 5 it misses 16 of the 25,216 sampled runs. These have a repair by another single
rotation (`k4/c4one.md` §3), not of this form.
- Smallest exception: n = 5, m = 9, sets [[0,2,5,6],[1,4,8],[3,7,8],[4,5,7],[6,7,8]],
  vals [[2,4,7,8],[2,4,3],[2,4,3],[3,2,4],[4,2,3]], one block, order (0, 4, 1, 2, 3), picks (6, 4, 7, 5, 8), ω = 2.

Choosing a proper subset O matters. In the smallest n = 3 case (m = 6, sets [[0,2,3,4],[1,2,5],[3,4,5]],
vals [[3,7,5,6],[3,4,2],[2,3,4]]), q must take {b_q, c_q} and leave the junk good 0 to agent 2: the EFX₀ allocation is
({3,4}, {1,2}, {0,5}).

**The theorem to prove (open).** *B₄ʷ for a chain end:* in a q-first run where q is frozen and exposed, some need
chain q → … → t and some O ⊆ R_q ∩ (J ∪ {Y_t}) make q a valid owner after the rotation. It holds at n ≤ 4 and fails
at n = 5 as stated, so the true statement needs a wider rotation.

B₄ʷ's proof gives the frame:
- since q holds its top, choosing v_q(O) > a_q leaves q with no needs (Lemma R(b));
- chain agents move up, so by monotonicity they are no more exposed than before;
- the remaining step is the count: one good per agent exposed against J ∪ {Y_t} must fit into the slots, and r keeps
  its slot.

The difficulty is that Lemma E(i) does not hold for W_t: an exposed 3-good agent need not lead its block if t was
processed before it.

## 19. Theorem B₄ʷ-end: rotating q to any chain end (2026-11-29; written proof, not yet refereed)

Theorem B₄ʷ rotates a frozen exposed 4-good agent along a need chain to r. This section does the same for a chain to
**any terminal t**, with the owner's bundle inside W_t := J ∪ B_t, and replaces B₄ʷ's conditions (i) and (ii) by the
count they were used to prove.

**Theorem B₄ʷ-end.** Let P be a state (a run of Phase 1 and envy-free upgrades) with q the only 4-good agent. Assume:
- q holds its top a_q, and q ∈ F;
- q = x₀ → x₁ → … → x_s = t is a need chain ending at a terminal t;
- O ⊆ R_q ∩ W_t.

Let P′ be the rotation: each x_i (1 ≤ i ≤ s) takes Y_{x_{i−1}}, B_t is released, and q takes the base O and joins U′.
So J′ = W_t ∖ O. Suppose
- **(a)** v_q(O) > v_q(a_q), and
- **(b′)** some C′ ⊆ J′ with |C′| ≤ S′ (the slots of P′) is such that no agent x ∉ U′, x ≠ q, is threatened, with
  its base in P′, by X_q := O ∪ (J′ ∖ C′).

Then q is a valid owner of P′: placing C′ into the slots (at most cap′ goods each) and giving the rest of J′ to q is
EFX₀. A sufficient form of (b′) is **(b)**: some H′ ⊆ J′ with |H′| ≤ S′ leaves every agent threatened by W_t with its
base not threatened by W_t ∖ H′. Take C′ ⊇ H′; then X_q ⊆ W_t ∖ H′, and monotonicity gives (b′).

*Proof.*
1. **Validity of P′.**
   - Each x_i takes Y_{x_{i−1}}, which it needed. So its new pick is ranked above its old one, and its needs shrink.
   - q is upgraded.
   - Every other agent keeps its base.

   So NA′ ⊆ NA. Then:
   - (V1): J′ ⊆ J ∪ B_t. Here J ∩ NA = ∅ by (V1) in P, and B_t ∩ NA = ∅ since t ∈ T.
   - (V2): the old upgraded bases avoid NA ⊇ NA′, and O ⊆ W_t avoids it too.
2. **The owner q.** By (a), no good is worth more to q than O, since a_q is q's top. So q's needs from its base are
   empty. Every other bundle has at most two goods, so after removing one good q sees at most one good, worth at most
   a_q < v_q(O) ≤ v_q(X_q). So q is never threatened.
3. **The other agents and the bundles of at most two goods.** As in Theorem 1′₄, an agent is threatened by a bundle of at
   most two goods only if it needs one of its goods. Those goods are:
   - singletons of frozen agents, which no one can be threatened by;
   - terminal picks, which are not in NA′;
   - slot goods from J′, which are not in NA′ by (V1);
   - upgraded pairs, which avoid NA′ by (V2).
4. **The other agents and X_q.** By (b′), no agent outside U′ other than q is threatened by X_q with its base. Its
   bundle contains its base, so by monotonicity it is not threatened by X_q with its bundle. Upgraded agents hold
   envy-free bases.
5. Only X_q has more than two goods, and frozen agents hold exactly their base. So Theorem 1′₄ (K4.LB4.S) applies. ∎

The proof does not use that q was inserted first; that was only needed for q to hold its top. With q first, q holds
a_q by construction, and (a) asks for a set of q's lower goods inside W_t worth more than a_q.

**How (b) can be proved in general.** Choose O ⊆ R_q ∩ J, so Y_t stays in J′, and put Y_t into H′. Classify E′:
- **(α)** Agents threatened through Y_t, that is, Y_t ∈ R_x. Keeping Y_t out serves all of them at once.
- **(β)** The rest are threatened by J alone, hence by W, so they lie in E_r (monotonicity).
  - They are not chain agents: a chain agent exposed w.r.t. W is a 3-good exposed agent, hence a block leader by
    Lemma E(i), but it is processed after q in q's block.
  - So they are 3-good leaders of blocks other than q's, one per block.

So (b) holds if no such x has {b_x, c_x} ⊆ O, and if P′ has a slot for Y_t besides one terminal per block of (β). The
only failure is an LB⁺-type bad case: every terminal of P′ is used by the leaders' chains. This is the counting step
that remains to be proved in general.

**Checked** (`k4/one4_b4w_end.py`; logs `results/k4_one4_b4w_end_n3.log`, `results/k4_one4_b4w_end_n4.log`,
`results/k4_one4_b4w_end_n5_sample300.log`). The checker evaluates (a) and (b′) directly: it searches for C′, but runs
no EFX₀ completion check. On the uncovered q-first runs, the hypotheses hold in:
- **every run at n = 3 (120) and n = 4 (4,368)**;
- 25,024 of 25,216 runs on a sample of 300 n = 5 cores.

The independent brute-force search (`k4/one4_b4w_end_cross.py` against `k4/one4_qfirst_repair.py`; logs
`results/k4_one4_b4w_end_cross_n4.log`, `results/k4_one4_b4w_end_cross_n5_sample300.log`) finds an EFX₀ completion in
every run where the hypotheses hold. Of the 192 sampled n = 5 runs where they fail, a rotation (with O allowed to
contain B_t) still works in 176, and none in 16.

*Correction (2026-11-29, 13:42 UTC).* The first version of this section stated hypothesis (b) with "threatened by W_t ∖
H′" and reported the counts from a checker whose threat test removed only goods the agent values. The definition of
`k4/c4.md` §1 removes any good of the bundle. With the correct test, (b) holds in only 4,104 of the 4,368 n = 4 runs.
The 264 others need the weaker (b′): there q's bundle is exactly O = {b_x, c_x} for an exposed leader x, which then
sees one good after a removal. The theorem is now stated with (b′), and the counts above come from the corrected
checker.

**Consequence.** With the q-first structure lemma (§17), every q-first run at n ≤ 4 is covered by:
- the theorems of `k4/c4.md`, with A₄⁺(o);
- or Theorem B₄ʷ-end, whose count is checked per run.

That is a written proof of C₄¹∃ at n ≤ 4, case by case. C₄¹∃ at n ≤ 4 was already known from the certificates, so the
gain is the proof structure, not the result. For all n, two things are open:
- the general count (b), via the (α)/(β) argument above;
- (Q-Tb) for the (Tb) runs.

At n = 5, (b′) also fails in 192 of the sampled runs.

## 20. The count of Theorem B₄ʷ-end from three structural conditions (2026-11-29; written proof, not yet refereed)

**Lemma (count).** Let P come from a q-first run, with q frozen and exposed, and q = x₀ → … → x_s = t a need chain to a
terminal t ≠ r. Let O ⊆ R_q ∩ J with v_q(O) > a_q, and let P′ be the rotation of Theorem B₄ʷ-end. Suppose:
- **(s1′)** the good Y_{x_{s−1}} is needed in P by no agent other than t, or q's block has a terminal of P other than t
  and r;
- **(s2)** no agent x of class (β) below has {b_x, c_x} ⊆ O;
- **(s3)** if r is in class (β), then for every leader x of class (β) whose need chains all end at r, x and r share a
  good of J ∖ O.

Then hypothesis (b) of Theorem B₄ʷ-end holds, so q is a valid owner of P′.

*Proof.* Since O ⊆ J, the good Y_t is not in O, and J′ = (J ∖ O) ∪ {Y_t}.

1. **Who is threatened.** Let x ∈ E′. Then x is 3-good, since q is the only 4-good agent and q ∈ U′. W_t ∩ NA′ = ∅
   (Theorem B₄ʷ-end, step 1), and the goods x ranks above its P′-pick are in NA′. So L′_x := R_x ∩ W_t lies below
   x's pick. If |L′_x| ≤ 1, then W_t minus any good is worth at most one good below the pick, and x is not threatened.
   So |L′_x| ≥ 2, x's pick is a_x, and L′_x = {b_x, c_x}. Keeping one of b_x, c_x out of X_q makes x safe.
2. **Two classes.**
   - (α): Y_t ∈ L′_x. All of them are served by putting Y_t into H′.
   - (β): Y_t ∉ L′_x, so {b_x, c_x} ⊆ J.
3. **Class (β) is off the chain, and its agents lead their blocks.**
   - A chain agent x_i (i ≥ 1) has its P-pick below its top (it needs Y_{x_{i−1}}). If b and c were junk, its P-pick
     would have to be its top, which is a contradiction.
   - So a (β) agent x keeps its base: its pick is a_x in P too, and b_x, c_x are junk, never picked in Phase 1. So at
     x's turn every good of R_x was available, and x was processed by an insertion step (I3): **x leads its block**.
     This is the argument of Lemma E(i), and it does not need x ∈ E_r.
   - Hence the (β) agents other than r lead distinct blocks, none of them block 0, whose leader is q.
4. **H′ and the slots.** Take H′ = {Y_t} ∪ {h_x}, with one good h_x ∈ {b_x, c_x} ∖ O for each (β) agent x; it exists
   by (s2). Assign distinct slots of P′:
   - **Y_t → t, or to the other terminal of q's block.** If Y_{x_{s−1}} is needed by no one but t, then after t takes it
     nobody needs it in P′ (needs only shrink), so t ∈ T′. Otherwise (s1′) gives a terminal of P in block 0 other
     than t and r, which keeps its pick and is in T′. Neither is τ(x) for a (β) leader, whose terminals lie in other
     blocks, and neither is r.
   - **h_x → τ(x)** for a (β) leader x: τ(x) is a terminal ending a need chain from x (x itself if x ∈ T). It lies
     in x's block, which is not block 0. So it is not on q's chain, keeps its pick, and is in T′, since
     NA′ ⊆ NA. Distinct blocks give distinct τ(x), all different from t.
   - **h_r → r**, if r is in class (β). r is not on the chain (t ≠ r), and r ∈ T′. If some (β) leader can only use
     τ(x) = r, (s3) gives a good of J ∖ O shared by x and r, and that one good serves both from r's slot.

   So |H′| ≤ S′, and every x ∈ E′ has a good of L′_x in H′. Then x sees at most one good of R_x in W_t ∖ H′, worth
   less than a_x, so it is not threatened. ∎

**(s1′) holds for a suitable chain, and (s3) always holds** (when q is first, frozen and exposed, with no need chain
to r). So only (s2) is a real hypothesis. *Precision (referee, 2026-11-30, `k4/one4_referee.md` §4):* (s1′) holds
for **some** need chain from q to the terminal t, namely the one constructed below, not for every chain. (s2) does
not depend on the chain, so the Corollary rotates q along that chain. If t has no pick (B_t = ∅), there is no Y_t,
and H′ consists of the goods h_x alone, with the same count.

*(s3).* A (β) leader x whose need chains all end at r lies in r's block (B2). If r is in class (β), r also leads its
block, by step 3. Two leaders of one block coincide, so x = r, which is excluded.

*(s1′).* Let t be the end of a need chain from q. If q's block has a terminal other than t and r, we are done.
Otherwise, let w be the agent processed last among those that have a need chain from q and whose pick t needs (the
chain's last agent is one). Suppose some u ≠ t also needs Y_w. Then u is in block 0 (B2) and is not upgraded.
- If u were a terminal, it would be r, since t and r are the only terminals of block 0. Then q → … → w → r would be a
  need chain to r, which is excluded.
- So u ∈ F. By (A4) it has a need chain to a terminal of block 0. That terminal is not r (that would again give a
  chain from q to r), so it is t.
- That chain is increasing in processing order (A4). Its last agent before t is processed after u, hence after w. It
  has a need chain from q (through w and u), and t needs its pick. This contradicts the choice of w.

So Y_w is needed by t alone, and the chain q → … → w → t satisfies (s1′). ∎

**Corollary.** In a q-first run where q is frozen and exposed with no need chain to r, suppose some O ⊆ R_q ∩ J with
v_q(O) > a_q satisfies (s2) for some need chain from q to a terminal t. Then rotating q to t, along a chain to t that
satisfies (s1′) (one exists, by the proof above), and making q the owner gives an EFX₀ allocation.

**Checked** (`k4/one4_b4w_end_s123.py`, with the corrected threat test of §19; logs `results/k4_one4_b4w_end_s123_n3.log`,
`results/k4_one4_b4w_end_s123_n4.log`, `results/k4_one4_b4w_end_s123_n5_sample300.log`).
- (s1) and (s3) hold in every run checked, as they must.
- (s2) holds, for some chain and O, in:
  - n = 3: 120 of 120;
  - n = 4: 4,104 of 4,368 (it fails in 264);
  - n = 5: 23,196 of 25,216 on the 300-core sample (it fails in 1,988).
- 32 of the sampled n = 5 runs have **no** O ⊆ R_q ∩ J worth more than a_q: there q's exposure needs Y_r.

In the runs where (s2) fails, every valid O contains {b_x, c_x} for some exposed leader x. Theorem B₄ʷ-end still
applies to all of them at n = 4, through (b′) with X_q = O: all other goods fit into slots, and x then sees one good of
{b_x, c_x} after a removal.

**So the q-first route now rests on three open statements:**
1. **(s2), or its replacement by (b′) with X_q = O,** when every valid O contains an exposed leader's {b_x, c_x}. That
   needs all other goods of J′ to fit into the slots.
2. **The runs with no O ⊆ R_q ∩ J worth more than a_q** (q's exposure depends on Y_r).
3. **(Q-Tb).**

## 21. The two-junk fallback (2026-11-29; written proof, not yet refereed)

**Lemma (two-junk fallback).** In the setting of Theorem B₄ʷ-end, suppose O ⊆ R_q ∩ J has two goods, v_q(O) > a_q,
and |J′| ≤ S′ (that is, ω′ ≤ 0 after the rotation). Then (b′) holds with C′ = J′, so X_q = O, and q is a valid owner.

*Proof.* Put all of J′ into the slots. Then X_q = O = {g₁, g₂} ⊆ J. An agent y outside U′ is threatened by X_q with
its base only if, after one good is removed, the single remaining good g_i is worth more to y than its base. That
means y ranks the junk good g_i above its pick, so y needs g_i. But junk goods are needed by no agent, by (I2) in P,
and needs only shrink (NA′ ⊆ NA). Upgraded agents hold envy-free bases. ∎

So the count of Theorem B₄ʷ-end holds if **(s2) or the fallback** holds. ((s1′) and (s3) always hold, §20.)

**Checked** (`k4/one4_b4w_end_fallback.py`; logs `results/k4_one4_b4w_end_fallback_n3.log`,
`results/k4_one4_b4w_end_fallback_n4.log`, `results/k4_one4_b4w_end_fallback_n5_sample300.log`). Uncovered q-first runs:

| n | runs | (s2) holds | (s2) fails, fallback holds | neither | no O ⊆ R_q ∩ J worth more than a_q |
|---|---|---|---|---|---|
| 3 | 120 | 120 | 0 | 0 | 0 |
| 4 | 4,368 | 4,104 | 264 | **0** | 0 |
| 5 (300 cores) | 25,216 | 23,196 | 1,828 | 160 | 32 |

**At n ≤ 4, every uncovered q-first run is covered by proved statements.** Each run is handled by:
- the q-first structure lemma (§17);
- Theorem B₄ʷ-end (§19);
- one of the count lemma (§20) with (s2), or the two-junk fallback.

The only per-run checks left are (s2) or the fallback's |J′| ≤ S′. The n = 4 structure of the 264 fallback runs is
uniform:
- q has exactly two junk goods, which form the only valid O;
- they are b_x and c_x of one free leader x;
- ω = 1.

On the n = 5 sample, (s2) ∨ fallback holds exactly in the 25,024 runs where (b′) holds (§19).

**Still open on the q-first route:**
1. A general proof that (s2) or the fallback holds. In the data, (s2) fails only when every valid O contains some
   free leader's {b_x, c_x}.
2. The 160 + 32 n = 5 sample runs covered by neither. A rotation with O containing B_t, or another chain, works in
   all but 16 of them (§19).
3. (Q-Tb).

## 22. The q-first route per profile (2026-11-29; computational)

C₄¹∃ needs, for each profile, **one** covered run. So the right count for the q-first route is per profile. A profile
is covered if some run with q inserted first is covered, either:
- by the theorems of `k4/c4.md` with A₄⁺(o), so the profile is not a FAIL line of `k4/c4check.c -X -P2 -Q -i2`; or
- by Theorem B₄ʷ-end with (b′) (§19), on one of its uncovered q-first runs.

`k4/one4_qfirst_profiles.py` (logs `results/k4_one4_qfirst_profiles_n3.log`, `results/k4_one4_qfirst_profiles_n4.log`,
and n = 5 in `results/k4_one4_qfirst_profiles_n5.log`):

| n | profiles with no q-first run covered by the theorems | rescued by B₄ʷ-end | covered by neither |
|---|---|---|---|
| 3 | 120 | 120 | **0** |
| 4 | 3,660 | 3,660 | **0** |
| 5 | 65,180 | 65,076 | **104** |

So at n ≤ 4 the q-first route covers every profile. At n = 5 it misses 104 profiles out of all strict profiles of the
1,735 certified cores. In each of these, every uncovered q-first run fails (b′).

Smallest such run: n = 5, m = 8, sets [[0,2,3,4],[1,6,7],[2,5,6],[3,5,7],[4,6,7]],
vals [[2,7,4,8],[2,4,3],[2,3,4],[3,4,2],[4,2,3]] (q = agent 0), one block, order (0, 4, 1, 3, 2),
picks (4, 6, 2, 5, 7), ω = 1. For these 104 profiles the route needs one more construction:
- a rotation of another frozen agent;
- or a rotation of q with O containing B_t (§19).

The proof status of the q-first route is:
- **proved:** the structure lemma (§17), Theorem B₄ʷ-end (§19), (s1′) and (s3) (§20), and the two-junk fallback
  (§21);
- **checked per run, not proved:** (s2) or the fallback, at n ≤ 4;
- **open:** (Q-Tb), which the theorems cover on all data, and the 104 n = 5 profiles.

## 23. q first plus one rotation covers every profile at n ≤ 5 (2026-11-29; evidence)

The 104 n = 5 profiles left by §22 need a rotation of an agent other than q. In the smallest one (n = 5, m = 8), every
EFX₀ allocation gives q its b_q, which is r's pick. That frees up only if r first moves up to its top, displacing
another agent. But LB₄ʳ's own search over single rotations (any frozen agent, any need chain, any O) does find them.

`k4/one4_qfirst_onerot.py` asks, for every strict profile: is there a run with q inserted first (`-Q`, with the rest
of the insertion sequence searched, `-i2`) that LB₄ʳ completes with **at most one rotation** (`-r1`)? Logs:
`results/k4_one4_qfirst_onerot_n3.log`, `results/k4_one4_qfirst_onerot_n4.log`, `results/k4_one4_qfirst_onerot_n5.log`.

| n | strict profiles | with no such run, under `-w0 -c0` (C₄¹'s conventions) / `-w1 -c0` / `-w1 -c1` |
|---|---|---|
| 3 | 119,232 | 0 / 0 / 0 |
| 4 | 7,247,232 | 0 / 0 / 0 |
| 5 | 574,615,296 | **0 / 0 / 0** |

So, on all data, **one construction suffices**: insert q first, choose the rest of the order, then make an owner, or
rotate one frozen agent along one need chain and then make an owner. Earlier, C₄¹ (every run) failed on 140 n = 5
run–profile pairs (`k4/c4one.md` §2), and Lemma X compared runs. This statement fixes the first insertion and asks for
existence over the rest.

**Target statement C₄¹-Q (open, not claimed).** Take every strict profile of a k = 4 core with one 4-good agent q. Some
run of Phase 1 whose first insertion is q, followed by envy-free upgrades, has a valid owner, or has a valid owner after
one rotation. With Theorem 1′₄, K4.ONE.FRAME, K4.CORE and K4.TIE, it would give TARGET₄¹.

What is proved toward it:
- q-first runs leave only two classes (§17);
- the rotation of q is valid under (b′) (§19);
- (b′) follows from (s2) or the two-junk fallback (§20–§21).

What is open:
- the general count;
- the rotations of agents other than q, needed for the 104 n = 5 profiles;
- (Q-Tb).

## 24. Theorem Φ: rotating another frozen agent; the fall of k covers the 104 profiles (2026-11-29; written proof, not yet refereed)

**What the 104 profiles need** (`k4/one4_other_rot.py`, brute force; log `results/k4_one4_other_rot_n5.log`). For every
uncovered q-first run of the 104 profiles §22 leaves, the script tried every rotation of LB₄ʳ's form:
- any frozen agent k;
- any need chain k → … → t;
- any nonempty O ⊆ R_k ∩ (J ∪ B_t);
- any owner.

**Every one of the 104 profiles has a working rotation with k ≠ q.** All of them have the same shape:

| rotation | profiles (runs) |
|---|---|
| k ≠ q frozen, chain k → r of length 1, O = R_k ∩ W_r a single good, owner k | 78 (104) |
| same, owner q | 30 (40) |
| same, owner another agent frozen in P | 8 (8) |
| same, owner a terminal | 4 (4) |
| k = q, chain of length 1 to a terminal, \|O\| = 2 with v_q(O) < a_q, owner q | 8 (8) |

The counts overlap. For each rotation the brute force records only the first owner that works, trying no owner and
then the agents by index, so q (agent 0) is often found before k. The exact check below finds owner k working in all
104 profiles. 96 profiles need k ≠ q.

**Theorem Φ (rotation of a frozen agent with a free owner).** Let P be a state (a run of Phase 1 and envy-free
upgrades) with q the only 4-good agent. Assume:
- k ≠ q is frozen and holds a pick Y_k;
- k = x₀ → x₁ → … → x_s = t is a need chain ending at a terminal t;
- O ⊆ R_k ∩ W_t is nonempty, with W_t = J ∪ B_t.

Let P′ be the rotation: each x_i (1 ≤ i ≤ s) takes Y_{x_{i−1}}, B_t is released, and k holds the base O. The needs in
P′ are:
- for a pick, the goods ranked above it;
- for k, N′_k = {x ∈ R_k ∖ O : v_k(x) > v_k(O)};
- for the upgraded agents of P, unchanged.

Suppose P′ is valid ((V1) and (V2)), o is an agent that is free in P′, and
- **(c′)** some C′ ⊆ J′ with |C′| ≤ S′ − cap′(o) leaves no agent j ≠ o other than the upgraded agents of P
  threatened, with its base in P′, by X_o := B′_o ∪ (J′ ∖ C′).

Then placing C′ into the slots of the agents other than o, and the rest of J′ into o's bundle, is EFX₀.

*Proof.* P′ is a pre-allocation in the sense of `k4/lb4.md` §1:
- every base lies in its agent's R: x_i's new pick is in R_{x_i}, since x_i needed it, and O ⊆ R_k;
- the bases are disjoint;
- every need set contains the value-based needs. For picks, "ranked above" is "worth more" (strict profile); for k
  and the upgraded agents, the needs are value-based.

Every base has at most two goods. k is 3-good and Y_k ∉ W_t (it is x₁'s pick), so |O| ≤ 2. The upgraded bases have two
goods, and the others one or none.

The completion gives each free agent j ≠ o at most cap′(j) = 2 − |B′_j| goods, and frozen agents nothing. So only X_o
can have more than two goods, and frozen agents hold exactly their base. (OC₄) holds:
- for j ≠ o not upgraded in P, by (c′) and monotonicity, since B′_j ⊆ X_j;
- for an upgraded agent j of P, envy-freeness of its base gives
  v_j(X_o ∖ h) ≤ v_j(R_j ∖ B_j) ≤ v_j(B_j) ≤ v_j(X_j).

Theorem 1′₄ (K4.LB4.S) applies. ∎

Like Theorem B₄ʷ-end, the content of Theorem Φ lies in its hypotheses: validity of P′ and the count (c′). Neither
needs a realization argument, since P′ is a state, not a run.

**The fall of k (s = 1, t = r).** In every one of the 104 profiles, Theorem Φ applies with the shape:
- k ≠ q is frozen, and r needs Y_k;
- r takes Y_k, and its pick Y_r (if it has one) is released;
- k holds its only good g in W_r = J ∪ B_r;
- k is the owner.

One lemma explains why this helps.

**Lemma (fall accounting).** In this setting, let R_k = {Y_k, g, h}. Suppose that v_k(h) < v_k(g), or that h lies in
no base of two goods. Then:
1. P′ is valid. k is free in P′, and r is frozen in P′.
2. B′_k ∪ J′ = W_r. So owner k's bundle in P′ and owner r's bundle in P range over the same set W_r. Owner r must
   keep B_r ∋ Y_r and may put any part of J into slots. Owner k must keep g and **may put Y_r into a slot**.
3. S′ − cap′(k) = S − cap(r) + |F_r| − ε, where:
   - F_r is the set of agents i ≠ k whose pick r ranks strictly between Y_k and Y_r (strictly below Y_k, if r has no
     pick), that no other agent needs in P, and that k does not need in P′ (they become free);
   - ε = 1 if v_k(h) > v_k(g) and h is the pick of an agent free in P (it becomes frozen), and ε = 0 otherwise.
4. Every agent other than k and r keeps its base, r's new pick ranks above its old one, and k values exactly one
   good of W_r. (So, against the same set W_r, r is threatened by no more bundles than before, and k by none in P.)

*Proof.*
1. **k ranks Y_k above g.** If g ∈ J, otherwise k would need a junk good, against (V1). If g = Y_r, otherwise k would
   need Y_r, but r is a terminal. So Y_k ∈ N′_k and r is frozen in P′.
   - Needs shrink for r (N′_r ⊆ N_r) and change only for k: N′_k ⊆ {Y_k, h}, with Y_k ∈ NA since r needs it. So
     NA′ ⊆ NA ∪ {h}.
   - (V1): J′ ⊆ W_r, W_r ∩ NA = ∅ ((V1) in P, and r ∈ T), and h ∉ W_r, since R_k ∩ W_r = {g}.
   - (V2): the two-good bases are the upgraded ones of P, which avoid NA, and they avoid h by hypothesis when k needs
     h.
   - g ∈ W_r and g ≠ h, so g ∉ NA′ and k is free.
2. J′ = W_r ∖ {g}.
3. Count the agents whose status changes:
   - r: free → frozen, so −cap(r);
   - k: frozen → free, so +1 = cap′(k);
   - the agents of F_r: r no longer needs their picks (they rank below Y_k), and by definition no one else does, so
     +1 each. Every other pick needed in P stays needed: by r if r ranks it above Y_k, and by its other needers
     otherwise;
   - the holder of h when ε = 1: −1.

   No other need changes.
4. r's new pick ranks above its old one. k's goods in W_r are {g}, and one good is never a threat. ∎

So the fall trades r's slot for k's, gains one slot per agent that only r needed, and frees Y_r from the owner's
bundle. In the 104 profiles q's exposure depends on Y_r (§20: no O ⊆ R_q ∩ J is worth more than a_q, or (b′) fails).
The fall lets Y_r go to a slot.

**Checked** (`k4/one4_rot_owner.py`, log `results/k4_one4_rot_owner_n5.log`). The script evaluates the hypotheses of
Theorem Φ exactly: validity of P′, o free in P′, and a search for C′ under the threat test of `k4/c4.md` §1. It also
confirms each completion with `k3algo.raw_efx0`.
- **All 104 profiles** have an uncovered q-first run satisfying them.
- In every one, the shape s = 1, t = r, |O| = 1, owner k works.
- There are **0** proof failures: the completion is EFX₀ wherever the hypotheses hold.

**Consequence: the q-first route covers every profile at n ≤ 5 through written theorems, checked per run.** Every
strict profile of every certified core with one 4-good agent and n ≤ 5 has a q-first run covered by one of:
- the theorems of `k4/c4.md` with A₄⁺(o), so the profile is not a FAIL line of `k4/c4check.c -X -P2 -Q -i2`;
- Theorem B₄ʷ-end with (b′), §19 (§22: all such profiles at n ≤ 4, and 65,076 at n = 5);
- Theorem Φ with (c′), for the other 104 n = 5 profiles.

C₄¹∃ at n ≤ 5 was already certified, so the gain is again the proof structure. Each theorem's count hypothesis is
checked per run. It is not yet derived from the structure of P.

**Open for all n.** The three counts:
- (b′) of B₄ʷ-end, "(s2) or fallback", §20–§21;
- (c′) of the fall of k, through the accounting lemma above;
- (Q-Tb).

A general proof also has to show that, when the count for q's rotation fails, a fall of some k is available: some
frozen k whose pick r needs, with R_k ∩ W_r a single good.

## 25. Per run: every uncovered q-first run is covered by B₄ʷ-end or by a fall (2026-11-29; evidence)

§22–§24 counted profiles. The two moves are stronger than that: they cover the q-first runs **one by one**.

**The fall of k, in general.** In a state P, let k ≠ q be frozen and let t be a terminal that needs Y_k. The fall:
- t takes Y_k, and B_t is released;
- k holds O = R_k ∩ W_t, which may be empty, in which case k has no pick and needs R_k;
- k is the owner.

Theorem Φ (§24) covers the case |O| ≥ 1. For O = ∅ its proof is unchanged: Theorem 1′₄ allows empty bases, and k then
has cap′(k) = 2.

**Data** (`k4/one4_fall.py`; logs `results/k4_one4_fall_n3.log`, `results/k4_one4_fall_n4.log`,
`results/k4_one4_fall_n5_sample300.log`, `results/k4_one4_fall_n5.log`). The script takes every uncovered q-first run
(KCASE lines of `k4/one4_qfirst.py`: every insertion sequence with q first that the theorems of `k4/c4.md` with
A₄⁺(o) leave open). On each run it checks the hypotheses of B₄ʷ-end with (b′), and of Theorem Φ for every fall with
owner k, exactly as in §24. It confirms each completion with `k3algo.raw_efx0` (0 failures).

| n | uncovered q-first runs | B₄ʷ-end (b′) holds | B₄ʷ-end fails, a fall with owner k holds | neither |
|---|---|---|---|---|
| 3 | 120 | 120 | 0 | 0 |
| 4 | 4,368 | 4,368 | 0 | 0 |
| 5 | 116,526 | 115,730 | **796** | **0** |

So on all data, **every q-first run is covered by one of three proved statements, checked on that run**:
- the theorems of `k4/c4.md`;
- Theorem B₄ʷ-end;
- Theorem Φ for a fall.

This is a statement about each state P, with no choice of run. q first is a fixed first step, and every order of the
rest works.

**Target statement C₄¹-Q∀ (open, not claimed).** Let P be any state reached by a run of Phase 1 whose first insertion
is the only 4-good agent q, followed by envy-free upgrades. Then:
- either the theorems of `k4/c4.md` with A₄⁺(o) cover P;
- or B₄ʷ-end applies to P with (b′), for some need chain from q and some O;
- or Theorem Φ applies to the fall of some frozen k ≠ q, with owner k.

With Theorem 1′₄, K4.ONE.FRAME, K4.CORE and K4.TIE, C₄¹-Q∀ gives TARGET₄¹. It contains (Q-Tb), since a (Tb) run not
covered by the theorems would have to satisfy one of the other two alternatives.

**The 796 runs that need the fall** (all n = 5). Every working fall in them ends at r, the last agent of Phase 1 that
is not upgraded (`k4/c4.md` (A1)), and r is needy. Two classes, each split into ω = 1 and ω = 2:

| class | runs | structure |
|---|---|---|
| (F1) | 208 | no O ⊆ R_q ∩ J is worth more than a_q; Y_r ∈ R_q, and r is in q's block |
| (F2) | 588 | some O ⊆ R_q ∩ J is worth more than a_q, but (b′) fails for every chain and O; Y_r ∉ R_q, and r is in another block |

Smallest (F1) run: n = 5, m = 8, the run of §22.

Smallest (F2) run: n = 5, m = 8, sets [[0,2,3,4],[1,4,7],[2,3,7],[5,6,7],[5,6,7]],
vals [[3,2,4,8],[3,4,2],[2,3,4],[2,3,4],[2,3,4]], order (0, 1, 2, 3, 4), picks (4, 1, 7, 6, 5), blocks (0, 0, 1, 1, 1),
J = {0, 2, 3}, ω = 1.
- Rotating q fails. q must take all of {0, 2, 3} to beat a_q = 4, and that contains b and c of the leader 2 of
  block 1.
- The fall works. r = 4 takes 6, k = 3 drops to 5, and the slot keeps 3 out of k's bundle, which protects q and agent
  2 at once.

**Where the theorems' count is conservative** (`k4/one4_owner_exact.py`; logs `results/k4_one4_owner_exact_n3.log`,
`results/k4_one4_owner_exact_n4.log`, `results/k4_one4_owner_exact_n5.log`). The script runs the exact owner test of
Theorem 1′₄ on P itself: some C ⊆ J with |C| ≤ S − cap(o), no agent other than the upgraded ones threatened by
B_o ∪ (J ∖ C).
- At n = 5 it finds owner r valid in 44,190 of the 116,526 uncovered runs, including **588 of the 796**: exactly
  class (F2).
- At n = 4, owner r is valid in 1,008 of the 4,368.

The theorems charge each exposed agent its own kept-out good (A₄⁺'s demand). The exact count lets one good protect
several agents, as in the (F2) example.

**What a proof of C₄¹-Q∀ needs.**
1. **(F2)** A Hall-type form of Theorem A₄⁺ for owner r: the kept-out goods form a hitting set of the exposed agents'
   threat families, which may share goods. In (F2), r is in a block other than q's.
2. **(F1)** Y_r is a good of q, and r is in q's block. The fall to r releases Y_r, and its accounting lemma (§24)
   counts the slots gained.
3. **The general count of B₄ʷ-end**, "(s2) or fallback", §20–§21. It covers 115,730 of the 116,526 runs.

## 26. Lemma S: one good protects q and a leader; it covers class (F2) (2026-11-29; written proof, not yet refereed)

The 588 runs of class (F2) (§25) have one shape (`k4/one4_shared.py`; logs `results/k4_one4_shared_n3.log`,
`results/k4_one4_shared_n4.log`, `results/k4_one4_shared_n5.log`, and the structure tally of §25):
- with owner r, the exposed agents are exactly q and the leader k\* of r's block (LB⁺'s bad case);
- no free agent is exposed;
- S − cap(r) = 1;
- one good of J protects both q and k\*.

The theorems of `k4/c4.md` charge q and k\* one kept-out good each, which is 2 > 1, so they do not cover these runs. The
following lemma gives the shared good.

**Lemma S.** Let P be a state (a run of Phase 1 and envy-free upgrades), r the last agent of Phase 1 that is not
upgraded, and W = J ∪ B_r. Suppose:
- q holds its top a_q, and B_r ∩ R_q = ∅;
- x ≠ r is a 3-good agent holding its top a_x, with b_x, c_x ∈ J;
- some g ∈ {b_x, c_x} lies in every O ⊆ R_q ∩ J with v_q(O) > v_q(a_q). Equivalently,
  v_q((R_q ∩ J) ∖ {g}) ≤ v_q(a_q).

Then neither q nor x is threatened by W ∖ {g} with its base.

*Correction (referee, 2026-11-30, `k4/one4_referee.md` §2).* The first version omitted x ≠ r. It is needed: for x = r,
a_r = B_r lies in W, and the proof's "a_x ∉ W" fails. The referee's instance is
sets [[0,1,2,3],[0,4,5],[5,1,2]], vals [[10,6,5,3],[4,3,2],[4,3,2]], order (0,1,2), with g = 1. Corollary S is not
affected: its x is exposed, and E_r excludes r.

*Proof.*
- **q.** Since B_r ∩ R_q = ∅, R_q ∩ (W ∖ {g}) = (R_q ∩ J) ∖ {g}. That set does not contain g, so it is worth at most
  v_q(a_q). So for every h, v_q((W ∖ {g}) ∖ {h}) ≤ v_q(a_q) = v_q(B_q).
- **x.** a_x is x's base, so a_x ∉ W, and R_x ∩ (W ∖ {g}) ⊆ {b_x, c_x} ∖ {g} is at most one good. That good is worth
  less than a_x, its top. ∎

**Corollary S (owner r with a shared good).** In the setting of Lemma S, suppose also:
- the agents exposed w.r.t. W (not upgraded, ≠ r, threatened by W with their base) are exactly q and x;
- S − cap(r) ≥ 1.

Then placing g into the slot of any free agent other than r, and the rest of J into r's bundle, is EFX₀.

*Proof.* P is valid and r is free (r ∈ T by (A1) of `k4/c4.md`). Only X_r = W ∖ {g} has more than two goods, and
frozen agents hold their bases. Check (OC₄) for each agent j ≠ r:
- q and x by Lemma S, since base ⊆ bundle;
- every other agent j that is not upgraded is not threatened by W, so not by X_r ⊆ W;
- upgraded agents hold envy-free bases.

Theorem 1′₄ (K4.LB4.S) applies. ∎

**Checked** (`k4/one4_shared.py`). The script evaluates the hypotheses exactly and confirms each completion with
`k3algo.raw_efx0`.

| n | uncovered q-first runs | B₄ʷ-end (b′) holds | of these, Corollary S also holds | (F1): Corollary S fails | (F2): Corollary S holds |
|---|---|---|---|---|---|
| 3 | 120 | 120 | 0 | 0 | 0 |
| 4 | 4,368 | 4,368 | 0 | 0 | 0 |
| 5 | 116,526 | 115,730 | 9,786 | 208 | **588 of 588** |

There are 0 proof failures. In (F1), the first hypothesis fails: B_r ∩ R_q ≠ ∅, since Y_r ∈ R_q.

**Why (F2) has this shape.** When B₄ʷ-end's (s2) fails (§20), every valid O contains {b_x, c_x} for an exposed leader
x of class (β). If x is the only such leader, every O ⊆ R_q ∩ J worth more than a_q contains b_x, which is the third
hypothesis of Lemma S with g = b_x. In (F2) that leader is k\*, and the two-junk fallback fails, so B₄ʷ-end does not
apply. Yet the very reason it fails, that q needs b_x to beat a_q, makes b_x protect q against owner r.

**C₄¹-Q∀ now rests on three counts.** Every uncovered q-first run at n ≤ 5 is covered by:
- **(a) B₄ʷ-end:** 115,730 runs at n = 5, with (b′) checked per run;
- **(b) Corollary S:** the 588 runs of (F2), with its hypotheses checked per run;
- **(c) the fall of k:** the 208 runs of (F1), with (c′) checked per run.

A proof for all n has to derive one of these from the structure of an uncovered q-first run. For (b), what is missing
is: "the exposed set is {q, k\*} and S − cap(r) ≥ 1" whenever B₄ʷ-end fails with an O ⊆ R_q ∩ J worth more than
a_q.

## 27. Lemma F: the fall when q needs Y_r; it covers class (F1) (2026-11-29; written proof, not yet refereed)

The 208 runs of class (F1) (§25) also have one shape (structure tally on all n = 5 runs; the hypotheses are checked
below):
- with owner r, q is the only exposed agent, and S − cap(r) = 1;
- q is threatened only through Y_r ∈ R_q, which owner r cannot keep out of its bundle;
- after the fall of a frozen k whose pick r needs, keeping out Y_r alone protects q.

**Lemma F.** Let P be a state, and r the last agent of Phase 1 that is not upgraded. Suppose:
- **(F-a)** q holds its top a_q, and v_q(R_q ∩ J) ≤ v_q(a_q);
- **(F-b)** no agent other than q, r, k and the upgraded agents is threatened by J with its base;
- **(F-c)** r holds a pick Y_r, and k ≠ q is frozen, holds Y_k, and is needed by r: r needs Y_k. Also:
  - R_k ∩ (J ∪ {Y_r}) = {g} with g ∈ J;
  - k's third good h lies in no base of two goods, or v_k(h) < v_k(g);
- **(F-d)** after the fall, S′ − cap′(k) ≥ 1. By the accounting lemma of §24, S′ − cap′(k) = S − cap(r) + |F_r| − ε.

Let P′ be the fall of k: r takes Y_k, Y_r is released, and k holds {g}. Then the following completion of P′ is EFX₀:
- Y_r goes into the slot of a free agent other than k;
- k's bundle is the rest of the junk, which is **exactly J**.

*Proof.*
1. **P′.** By the accounting lemma (§24), using (F-c), P′ is valid, k is free, and r is frozen.
2. **k's bundle.** J′ = (J ∖ {g}) ∪ {Y_r}. With Y_r placed in a slot, X_k = {g} ∪ (J ∖ {g}) = J. Check (OC₄) for
   every j ≠ k:
   - **q:** v_q(J ∖ {h}) ≤ v_q(R_q ∩ J) ≤ v_q(a_q) by (F-a), and q's base is {a_q}.
   - **r:** its base is now {Y_k}. r is 3-good: r ≠ q, because r needs Y_k while q holds its top and needs nothing. r ranks Y_k above Y_r. Every good of R_r
     ranked above Y_r is needed by r, so it is not junk ((V1) in P). Hence R_r ∩ J contains at most r's third good,
     ranked below Y_r. One good, worth less than Y_k, is no threat.
   - **Other agents that are not upgraded:** their bases are unchanged, and (F-b) applies.
   - **Upgraded agents:** they hold envy-free bases.
3. **The slot.** The free agent receiving Y_r exists by (F-d).
4. Only X_k has more than two goods, and frozen agents hold their bases. Theorem 1′₄ (K4.LB4.S) applies, with owner k
   free. ∎

So the fall of k is **owner r with its own pick moved into a slot**. The owner's bundle J is the same as in P. r gives
up Y_r and takes k's pick, which it prefers. k, who values only g in W_r, takes r's role as owner.

**Checked** (`k4/one4_fall_f1.py`; logs `results/k4_one4_fall_f1_n3.log`, `results/k4_one4_fall_f1_n4.log`,
`results/k4_one4_fall_f1_n5.log`). The script evaluates (F-a) to (F-d) exactly. It also checks the accounting
identity, computing F_r and ε from their definitions in §24, and confirms each completion with `k3algo.raw_efx0`.
- Lemma F holds in **all 208 runs of (F1)**.
- (F-a) fails in every other uncovered run except 720 B₄ʷ-end runs, where (F-b) fails.
- There are 0 proof failures and 0 accounting failures.

**The q-first route at n ≤ 5, summarized.** Every uncovered q-first run is covered by a written theorem whose
hypotheses are checked on that run (§25–§27):

| hypotheses | statement | uncovered q-first runs at n = 5 (of 116,526) |
|---|---|---|
| some O ⊆ R_q ∩ J with v_q(O) > a_q | B₄ʷ-end with (b′) | 115,730 |
| some O ⊆ R_q ∩ J with v_q(O) > a_q | Corollary S (exposed {q, k\*}, one slot) | 588 (F2) |
| v_q(R_q ∩ J) ≤ a_q | Lemma F (the fall of k; owner bundle J, Y_r in a slot) | 208 (F1) |

At n ≤ 4, B₄ʷ-end covers every uncovered q-first run.

**The dichotomy behind the table.**
- **q's junk alone beats a_q.** Then q can be rotated (B₄ʷ-end). If that fails, a shared good protects q and k\*
  (Corollary S).
- **q's junk alone does not beat a_q.** Then Y_r is what threatens q, and the fall of k moves it into a slot
  (Lemma F).

**What remains for a proof for all n.** Derive, in an uncovered q-first run, the remaining hypotheses of these three
statements from the structure of P:
- (b′) of B₄ʷ-end;
- the exposed set and the slot of Corollary S;
- (F-b), (F-c) and (F-d) of Lemma F.

(F-a), and the matching first hypothesis of Corollary S, split the cases.

## 28. Theorem A₄ˢ(o): Theorem A₄⁺(o) with one joint kept-out set (2026-11-29; written proof, not yet refereed)

Theorem A₄⁺(o) (`k4/c4one.md` §5) charges each exposed agent separately:
- one slot for a free agent that protects itself (Lemma 2₄);
- ρ_o(x) kept-out goods for the others.

Corollary S (§26) showed that one good can serve two agents. The general form is a direct strengthening.

**Theorem A₄ˢ(o).** Let P, o, W_o, E_o and S be as in Theorem A₄⁺(o), and let E_o^f ⊆ E_o be the agents with
dem(x) = 1 there (free, holding a pick, at most one good of R_x in B_o). Define the demand
demˢ(o) = min over F′ ⊆ E_o^f of ( |F′| + min{ |D| : D ⊆ J, no x ∈ E_o ∖ F′ is threatened by W_o ∖ D with its base } ).
If demˢ(o) ≤ S − cap(o), then o is a valid owner (with its needs from its base).

*Proof.* Take F′ and D attaining the minimum. The completion of Theorem A₄⁺(o)'s proof works with one change:
1. fill the slots of the agents of F′ first, each with its ≻-best junk good (Lemma 2₄ protects each of them, since
   later placements only shrink X_o);
2. then place the goods of D that are still unplaced into the remaining slots of agents other than o;
3. fill the rest of the slots with junk, and let X_o = B_o ∪ (J ∖ C).

This uses at most |F′| + |D| ≤ S − cap(o) slots before the filling, so D ⊆ C. Then:
- every x ∈ E_o ∖ F′ is not threatened by W_o ∖ D, hence not by X_o ⊆ W_o ∖ D (monotonicity);
- every other agent that is not upgraded is not threatened by W_o ⊇ X_o;
- upgraded agents hold envy-free bases.

Theorem 1′₄ applies as in A₄⁺(o). ∎

Since D may serve several agents and F′ may be empty, demˢ(o) is at most A₄⁺(o)'s demand Σ dem(x). Corollary S is the
case E_r = {q, x}, F′ = ∅, D = {g}.

**Checked** (`k4/one4_a4s.py`; logs `results/k4_one4_a4s_n3.log`, `results/k4_one4_a4s_n4.log`,
`results/k4_one4_a4s_n5.log`). On every uncovered q-first run, the script computes both demands for every owner A₄⁺(o)
allows. It builds the completion of the proof for every owner A₄ˢ certifies and runs `k3algo.raw_efx0` on it: 0 proof
failures.

| n | uncovered q-first runs | deficit of A₄⁺(r) (= demand − (S − cap(r))) | owner r certified by A₄ˢ(r) | some owner certified by A₄ˢ |
|---|---|---|---|---|
| 3 | 120 | 1 in all | 0 | 24 |
| 4 | 4,368 | 1 in all | 1,008 | 2,724 |
| 5 | 116,526 | 1 in 111,066, 2 in 5,460 | 44,190, including all 588 of (F2) | 74,722 |

Owner r is certified by A₄ˢ(r) in exactly the runs where the exact owner test of §25 finds it valid: 1,008 at n = 4
and 44,190 at n = 5.

**A structural fact on the data.** In every uncovered q-first run at n ≤ 5, A₄⁺(r) misses by exactly one or two slots,
and never more. Two consequences follow.
- The theorems of `k4/c4.md` fail by a bounded amount. A proof of C₄¹-Q∀ needs to recover at most two slots, by one
  of:
  - sharing (A₄ˢ);
  - the rotation of q (B₄ʷ-end, which frees q's demand and uses block 0's terminal);
  - the fall of k (Lemma F, which moves Y_r out).
- The natural lemma to prove next, toward a general count: **in a q-first run with owner r, the exposed agents other
  than q fit into the slots, apart from LB⁺'s bad case.** The bad case is the leader k\* of r's block being exposed.
  So the deficit is at most ρ_r(q) + 1.

## 29. Lemma D: exactly where owner r's count fails in a q-first run (2026-11-29; written proof, not yet refereed)

This section gives a precise statement of the counting step that fails with one 4-good agent, when q is inserted
first.

**Setting.** P is a state from a q-first run (q the only 4-good agent) with envy-free upgrades and ω ≥ 1. The other
notation:
- r is the last agent of Phase 1 that is not upgraded, so r ∈ T by (A1), and W = J ∪ B_r;
- block 0 is q's block, led by q, and B\* is r's block, with leader k\*;
- T₀ is the set of terminals of block 0 other than r;
- ρ(q) is the least |D|, over D ⊆ R_q ∩ J, such that q is not threatened by W ∖ D with its base. It is 0 if q is not
  exposed, and ∞ if no such D exists;
- β = 1 if k\* ≠ q is exposed and frozen and every need chain from k\* ends at r (LB⁺'s bad case without its
  disjointness clause), and β = 0 otherwise;
- demˢ(r) is the demand of Theorem A₄ˢ(r) (§28).

**Lemma D.** demˢ(r) − (S − cap(r)) ≤ max(0, ρ(q) − |T₀|) + β.

*Sharpened form (referee, 2026-11-30, `k4/one4_referee.md` §3).* The same assignment gives one slot per unit of A₄⁺(r)'s
demand Σ dem(x). In the bad case, k\*'s good may take a slot of T₀ that q does not use. So
**demˢ(r) − (S − cap(r)) ≤ dem⁺(r) − (S − cap(r)) ≤ max(0, ρ(q) + β − |T₀|)**, where dem⁺ is A₄⁺(r)'s demand.

*Proof.* By Lemma E (`k4/c4.md` §2), every exposed agent other than q is 3-good. It holds its top a_x, has
L_x = {b_x, c_x}, and leads its block, so blocks contain at most one such agent each, and none lies in block 0 (led by
q). Let π_x = {b_x, c_x} ∩ J. It is nonempty, since at most one of b_x, c_x is Y_r. Assign distinct slots of agents
other than r:
- **x ∈ E_r ∩ T, x ≠ q:** x is free, holds a pick, and has at most one good of R_x in B_r (|B_r| ≤ 1). Put x into F′.
  It uses its own slot (Lemma 2₄).
- **x ∈ E_r ∩ F, x ∉ B\*, x ≠ q:** put one good h_x ∈ π_x into D and assign it the slot of τ(x), the end of a need
  chain from x (A4). τ(x) lies in x's block, which is neither block 0 nor B\*, so τ(x) ≠ r. τ(x) ≠ x, and x is the only
  exposed agent of its block, so τ(x) is not in F′.
- **x = k\* ∈ E_r ∩ F, k\* ≠ q:** if some need chain from k\* ends at a terminal t′ ≠ r, put h_x ∈ π_x into D and assign
  it t′. t′ is in B\*, is not exposed, and is not r. Otherwise β = 1, and h_x is put into D with no slot.
- **q:** put a set D_q with |D_q| = ρ(q) into D. Up to |T₀| of its goods get the slots of T₀, one each, and the rest
  get no slot. T₀ lies in block 0 and contains no exposed agent other than q, and q ∈ F holds no slot.

The assigned slots are distinct, since they lie in distinct blocks or are distinct terminals of one block. Each
terminal has cap ≥ 1. So |F′| + |D| ≤ (S − cap(r)) + max(0, ρ(q) − |T₀|) + β.

The pair (F′, D) is admissible in the definition of demˢ(r):
- every x ∈ E_r ∖ F′ other than q has a good of π_x in D, so R_x ∩ (W ∖ D) has at most one good, worth less than a_x;
- q is not threatened by W ∖ D_q, hence not by W ∖ D. ∎

**Consequence: the failing count, precisely.** By Theorem A₄ˢ(r), owner r is valid unless ρ(q) > |T₀| or β = 1. A
q-first run that no owner-r theorem covers is therefore in one of two cases:
- **(U1)** q needs more kept-out goods than block 0 has terminals besides r;
- **(U2)** LB⁺'s bad case holds for k\* in a block other than q's.

**Checked** (`k4/one4_deficit.py`; logs `results/k4_one4_deficit_n3.log`, `results/k4_one4_deficit_n4.log`,
`results/k4_one4_deficit_n5.log`). The script checks the inequality on every uncovered q-first run: **0 violations**.
The data is narrower than the lemma:

| n | uncovered q-first runs | \|T₀\| | (ρ(q), β) |
|---|---|---|---|
| 3 | 120 | 1 in all | (2, 0) in all |
| 4 | 4,368 | 1 in all | (2, 0) in all |
| 5 | 116,526 | 1 in all | (2, 0): 92,636; (1, 1): 17,446; (2, 1): 6,444 |

So on all data, **block 0 has exactly one terminal besides r, and q needs at most two kept-out goods**. The deficit is
at most 2, matching §28. The repairs then line up with the two cases:
- **(U1), ρ(q) = 2 > |T₀| = 1.** Rotate q to the terminal of T₀ (B₄ʷ-end), so that q needs no kept-out good. If q's
  junk does not beat a_q, use the fall of k instead (Lemma F).
- **(U2), β = 1.** Share a good between q and k\* (Corollary S, Theorem A₄ˢ), or rotate q.

**Next.** To finish C₄¹-Q∀:
1. show that the repair of each case applies in general, using Lemma D's case split as the frame;
2. explain why |T₀| = 1 and ρ(q) ≤ 2 in uncovered runs. If |T₀| ≥ 2, or q needs at most |T₀| goods, and β = 0, then
   Lemma D gives owner r directly.

## 30. Lemma P: a two-good rotation of q lowers ω; the case split of Lemma D, completed at ω = 1 (2026-11-29; written proof, not yet refereed)

**Lemma P.** In the setting of Theorem B₄ʷ-end, suppose:
- O ⊆ R_q ∩ J has two goods, with v_q(O) > v_q(a_q);
- the chain end t is still a terminal of P′ (its new pick Y_{x_{s−1}} is needed by no agent of P′).

Then ω′ ≤ ω − 1.

*Proof.*
- **J′.** t is a terminal, so it is not upgraded, and B_t = {Y_t} or ∅. So J′ = (J ∖ O) ∪ B_t, and
  |J′| = |J| − 2 + |B_t|.
- **Slots.** Compare each agent's cap in P and P′:
  - q has cap 0 in both: frozen in P, upgraded in P′.
  - The chain agents x_i (1 ≤ i < s) have cap 0 in P, since they are frozen.
  - t has cap(t) = 2 − |B_t| in P and cap′(t) = 1 in P′.
  - Every other agent keeps its base. NA′ ⊆ NA (B₄ʷ-end, step 1; q has no needs since v_q(O) > a_q), so such an
    agent frozen in P′ was frozen in P, and its cap does not drop.

  So S′ ≥ S − (2 − |B_t|) + 1 = S − 1 + |B_t|.
- Hence ω′ = |J′| − S′ ≤ ω − 1. ∎

**Corollary P.** Suppose P is a q-first state with q frozen and exposed, no need chain from q to r, ω = 1, and some
O ⊆ R_q ∩ J with two goods and v_q(O) > a_q. If q's block has exactly one terminal t₀ other than r, then B₄ʷ-end
applies. The rotation of q along a chain to t₀, with base O, leaves ω′ ≤ 0, and q is a valid owner of P′ by the
two-junk fallback (§21).

*Proof.* The proof of (s1′) (§20) gives a need chain q → … → w → t₀ with Y_w needed in P by t₀ alone. Needs only
shrink, so t₀ ∈ T′. Lemma P gives ω′ ≤ 0, and §21 applies. ∎

**When block 0 has one terminal** (corrected 2026-11-30 after the referee, `k4/one4_referee.md` §3). In a q-first run
with q frozen and no need chain to r, q's chains end at terminals of block 0 other than r (A4), so |T₀| ≥ 1.
- An uncovered run is one where A₄⁺(r) fails, so dem⁺(r) > S − cap(r). By the sharpened Lemma D, ρ(q) + β > |T₀|.
- With β = 0 and ρ(q) ≤ 2, this gives **|T₀| = 1**. (The first version cited the demˢ form, which is not what defines
  "uncovered".)
- With β = 1, it gives only |T₀| ≤ ρ(q). **The case β = 1, ρ(q) = 2, |T₀| = 2 is not excluded, and it occurs at n = 6**
  (§33). There Corollary P's proof, which needs |T₀| = 1 for its chain, does not apply as written.

**Checked** (`k4/one4_lemma_p.py`; logs `results/k4_one4_lemma_p_n3.log`, `results/k4_one4_lemma_p_n4.log`,
`results/k4_one4_lemma_p_n5.log`). The script takes every chain whose end stays a terminal and every two-good
O ⊆ R_q ∩ J, on every uncovered q-first run. It finds:
- ω′ ≤ ω − 1 in all of them, with 0 violations (288, 9,816 and 270,658 pairs at n = 3, 4, 5);
- at ω = 1 with a valid O, the fallback applies in all of them (216, 7,644 and 177,602);
- |T₀| = 1 in every uncovered run with β = 0 and ρ(q) ≤ 2.

**Where (s2) fails** (structure tally on all uncovered q-first runs with a valid O). In every such run, exactly one
leader x has {b_x, c_x} ⊆ Q = R_q ∩ J.

| case | runs at n = 5 | covered by |
|---|---|---|
| β = 0, \|Q\| = 2, Y_r ∈ R_q, ω = 1 | 2,772 | Corollary P |
| β = 0, \|Q\| = 2, Y_r ∈ R_q, ω = 2 | 444 | the fallback (checked per run; why it holds is open) |
| β = 1, \|Q\| = 2, ω = 1 | 150 + 1,908 + 180 | Corollary P |
| β = 1, \|Q\| = 3, ω = 1, a two-good valid O exists | 168 | Corollary P |
| β = 1, \|Q\| = 3, no two-good valid O (class F2) | 588 | Corollary S (§26) |

At n = 4 the only case is the first (264 runs).

**The proof of C₄¹-Q∀ so far, for an uncovered q-first run.**
1. **(U1) or (U2)** (Lemma D). For β = 0, |T₀| = 1 (above).
2. **Some O ⊆ Q is worth more than a_q.**
   - If (s2) holds: B₄ʷ-end, by the count lemma (§20).
   - If (s2) fails and a two-good valid O exists with ω = 1: Corollary P.
   - If (s2) fails and no two-good valid O exists: Corollary S, if its hypotheses hold.
   - **Open:** (s2) failing with ω ≥ 2 (444 runs at n = 5), and why (s2) fails only with one pair inside Q.
3. **No O ⊆ Q is worth more than a_q (F-a):** Lemma F. **Open:** deriving (F-b), (F-c) and (F-d).
4. **Open:** deriving Corollary S's hypotheses (the exposed set {q, k\*} and a free slot) in class F2.

## 31. Theorem S⁺: one good protects q and any exposed leader; class (F2) derived (2026-11-30; written proof, not yet refereed)

Corollary S (§26) assumed two things that need not hold in general:
- the exposed set is exactly {q, x};
- a slot is free.

Lemma D's count makes both unnecessary. Use the notation of §29: r, W = J ∪ B_r, T₀, π_x = {b_x, c_x} ∩ J, and
Q = R_q ∩ J.

**Theorem S⁺.** Let P be a q-first state with ω ≥ 1 in which q holds a_q. Suppose:
- (i) B_r ∩ R_q = ∅;
- (ii) T₀ ≠ ∅;
- (iii) some 3-good x ∈ E_r, x ≠ q, and some g ∈ π_x satisfy v_q(Q ∖ {g}) ≤ v_q(a_q).

Then demˢ(r) ≤ S − cap(r), so owner r is valid by Theorem A₄ˢ(r).

*Proof.* Take the assignment in the proof of Lemma D, with two changes:
- **(a)** q gets no kept-out set of its own (D_q = ∅);
- **(b)** x's kept-out good is g.

If x ∈ T, x leaves F′ and g goes into x's own slot. If x is frozen, g takes the slot Lemma D gave x: τ(x), or t′
when x = k\* is not in the bad case. If x = k\* in the bad case, g takes the slot of a terminal t₀ ∈ T₀, which (a)
leaves unused. If β = 1 and x ≠ k\*, k\*'s good takes t₀ instead.

Every good of D then has its own slot, so |F′| + |D| ≤ S − cap(r). The pair is admissible:
- **q:** by (i), R_q ∩ (W ∖ D) ⊆ Q ∖ {g}, which is worth at most v_q(a_q) by (iii). So q is not threatened by
  W ∖ D.
- **x:** R_x ∩ (W ∖ D) ⊆ π_x ∖ {g} holds at most one good, worth less than a_x (Lemma E(i)).
- **Everyone else:** as in Lemma D. ∎

**Corollary S⁺ (class F2).** In a q-first run with q frozen and exposed and no need chain to r, suppose |Q| = 3, some
O ⊆ Q is worth more than a_q, and for some 3-good x holding its top, {b_x, c_x} lies inside every such O. Then owner r
is valid.

*Proof.* Check the hypotheses of Theorem S⁺:
- **(i):** |Q| = 3 gives R_q = {a_q} ∪ Q. Y_r is neither q's pick nor junk, so B_r ∩ R_q = ∅.
- **(ii):** q's need chains end at terminals of block 0 other than r (A4), so T₀ ≠ ∅.
- **(iii) with g = b_x, if x ≠ r:** Q ∖ {b_x} does not contain {b_x, c_x}, so it is worth at most a_q. x ∈ E_r,
  because W ⊇ Q contains b_x, c_x and a third good, and x is balanced (b_x + c_x > a_x).
- **Case x = r** (added 2026-11-30; the referee found that the first version's step "x ∈ E_r" fails here, since E_r
  excludes r: `k4/one4_referee.md` §1). Apply Lemma D directly.
  - r holds its top a_r with b_r, c_r ∈ J. So at r's turn all of R_r was available, r was processed by an insertion
    step (I3), and r leads B\*. Thus k\* = r ∈ T, and β = 0.
  - With g = b_r, q is not threatened by W ∖ {g}, as in (i) and (iii). So ρ(q) ≤ 1 ≤ |T₀|.
  - Lemma D gives demˢ(r) ≤ S − cap(r).

  Referee's instance: sets [[0,1,2,3],[0,4,5],[5,1,2]], vals [[10,6,5,3],[4,3,2],[4,3,2]], order (0,1,2). Here
  E_r = {q}, and owner r is valid with ({0}, {1,4}, {2,3,5}). ∎

Corollary S is the special case of Theorem S⁺ in which E_r = {q, x}. There S − cap(r) ≥ 1 is not needed, since
T₀ ≠ ∅ supplies the slot.

**Checked** (`k4/one4_shared_plus.py`; logs `results/k4_one4_shared_plus_n3.log`, `results/k4_one4_shared_plus_n4.log`,
`results/k4_one4_shared_plus_n5.log`). On every uncovered q-first run at n ≤ 5:
- the hypotheses of Theorem S⁺ hold in 10,734 runs at n = 5. In each, A₄ˢ(r) certifies owner r, and raw_efx0 confirms
  the completion;
- the hypotheses of Corollary S⁺ hold in 756 runs, which include **all 588 runs of class F2**. In each, the hypotheses
  of Theorem S⁺ hold;
- there are 0 violations. At n ≤ 4 no run has a valid O with (s2) failing at |Q| = 3, so the counts are 0.

**The case split after §31, for an uncovered q-first run.**
1. **Some O ⊆ Q is worth more than a_q.**
   - **(s2) holds:** B₄ʷ-end (§20).
   - **(s2) fails and |Q| = 3:** if one leader's pair lies inside every valid O, Corollary S⁺ applies. Otherwise, a
     two-good valid O at ω = 1 gives Corollary P.
   - **(s2) fails and |Q| = 2:** Q = {b_x, c_x} is the only valid O. At ω = 1, Corollary P applies.
   - **Open:**
     - ω ≥ 2 with |Q| = 2 (444 n = 5 runs; there x = r and Y_r ∈ R_q, and the fallback holds per run);
     - showing that when (s2) fails, a single leader's pair lies inside every valid O (true on all data).
2. **No O ⊆ Q is worth more than a_q:** Lemma F. **Open:** deriving (F-b), (F-c) and (F-d).

## 32. Lemma T: owner t₀ when r's own pair is q's junk (2026-11-30; written proof, not yet refereed)

The open case of §30–§31 has 444 runs at n = 5. They all have β = 0, Q = R_q ∩ J = {b_r, c_r} for r itself (a 3-good r
holding its top a_r), Y_r ∈ R_q and ω = 2. Rotating q then works only through the fallback, which needs one extra
freed agent; why that agent exists is open. In all 444 runs there is a simpler repair: **make t₀ the owner instead of
r**. Then r is an ordinary free terminal, and its own slot takes a good of its pair, which protects r and q at once.

**Lemma T.** Let P be a q-first state with ω ≥ 1 in which q holds a_q. Use r, W_r, T₀ and β as in §29. Suppose:
- **(T-a)** r is 3-good, holds its top a_r, and b_r, c_r ∈ J;
- **(T-b)** T₀ = {t₀} with B_{t₀} ∩ R_q = ∅, and some g ∈ {b_r, c_r} has v_q((R_q ∩ J) ∖ {g}) ≤ v_q(a_q);
- **(T-c)** every agent x ∉ U, x ≠ t₀, threatened by W_{t₀} := J ∪ B_{t₀} with its base, is q, r, or in E_r;
- **(T-d)** β = 0.

Then demˢ(t₀) ≤ S − cap(t₀), so owner t₀ is valid by Theorem A₄ˢ(t₀).

*Proof.* Take the assignment of Lemma D for owner r, with two changes:
- q gets no kept-out set of its own;
- g goes into r's own slot. r holds a pick, so cap(r) = 1, and that slot is unused, since r was Lemma D's owner.

Lemma D gave t₀'s slot only to q: the slots τ(x) lie in blocks other than block 0, and t′ lies in B\*, which is not
block 0 when β is defined through k\* ≠ q. So none of the slots used is t₀'s, and they are distinct:
|F′| + |D| ≤ S − cap(t₀).

Admissibility against W_{t₀}. By (T-c), only the following agents need checking:
- **x ∈ E_r ∖ {q} (Lemma E: a 3-good leader holding a_x).** R_x ∩ W_{t₀} ⊆ {b_x, c_x}, and D removes one of them. So
  at most one good remains, worth less than a_x. A free x in F′ protects itself with its own slot by Lemma 2₄, since
  |B_{t₀} ∩ R_x| ≤ 1.
- **q.** By (T-b), R_q ∩ (W_{t₀} ∖ D) ⊆ (R_q ∩ J) ∖ {g}, which is worth at most v_q(a_q).
- **r.** a_r is its base, b_r and c_r are junk, and r is 3-good, so B_{t₀} ∩ R_r = ∅. Then R_r ∩ (W_{t₀} ∖ D) ⊆
  {b_r, c_r} ∖ {g}: one good, worth less than a_r.

Agents that are not exposed w.r.t. W_{t₀} are safe by monotonicity, and upgraded agents hold envy-free bases. ∎

**Checked** (`k4/one4_owner_t0.py`; logs `results/k4_one4_owner_t0_n3.log`, `results/k4_one4_owner_t0_n4.log`,
`results/k4_one4_owner_t0_n5.log`). The script evaluates (T-a) to (T-d) exactly on every uncovered q-first run.
Wherever they hold, it confirms owner t₀ through A₄ˢ(t₀), whose completion is checked by raw_efx0.
- The hypotheses hold in **all 444 runs of the open case**, and in 12,000 other runs at n = 5, 1,008 at n = 4 and 24
  at n = 3.
- There are 0 violations.
- (T-c) is checked per run. In the 444 runs no agent is threatened through t₀'s pick unless it already is through r's.

**The case split after §32, for an uncovered q-first run.**
1. **Some O ⊆ Q is worth more than a_q.**
   - **(s2) holds:** B₄ʷ-end (§20).
   - **(s2) fails and |Q| = 3:** Corollary S⁺ (§31), if one leader's pair lies inside every valid O. Otherwise,
     Corollary P.
   - **(s2) fails, |Q| = 2, ω = 1:** Corollary P.
   - **(s2) fails, |Q| = 2, ω ≥ 2:** Lemma T, with (T-c) checked per run (all 444 runs at n = 5).
2. **No O ⊆ Q is worth more than a_q:** Lemma F.

**Still open:**
- (T-c), and showing that when (s2) fails and |Q| = 2, the pair inside Q is r's (true on all data);
- the unique pair when |Q| = 3;
- deriving the hypotheses of Lemma F.

## 33. Referee report, corrected counts, and an n = 6 sample (2026-11-30)

**Referee** (`k4/one4_referee.md`, an independent pass over §17–§31).

| verdict | items | status |
|---|---|---|
| error in the statement | §26 Lemma S (x ≠ r was missing) | corrected in §26 |
| error in the proof (statement true) | §31 Corollary S⁺ (the step "x ∈ E_r" fails for x = r) | repaired in §31 through Lemma D |
| gap | §30 "\|T₀\| = 1" (the demand cited was the wrong one; β = 1 not covered) | corrected in §30; the case β = 1, ρ(q) = 2, \|T₀\| = 2 is open |
| gap, precision | §20 (s1′) holds for a suitable chain, not every chain; B_t = ∅ | corrected in §20 |
| gap, minor | §24 F_r when r has no pick; item 4 of the accounting lemma | corrected in §24 |
| correct | §17, §19 (B₄ʷ-end), §21, §24 Theorem Φ, §27 Lemma F, §28 A₄ˢ(o), §29 Lemma D (now sharpened), §30 Lemma P and Corollary P, §31 Theorem S⁺ | — |

The referee also re-implemented the definitions independently and tested every lemma on 630,419 random q-first states
(n = 3–6, random sets and values, not cores). The only failures were the x = r cases above.

**What the counts count** (referee's checker audit, `k4/one4_referee.md` §A). `k4/c4check.c` enumerates profiles
lazily, and a KCASE line is **one representative profile** of a leaf of its type-set split. The downstream scripts
compare values that c4check did not compare, so their verdicts are established for the representative only. So every
count of "uncovered q-first runs" in §17–§32, and every profile count in §22–§24, counts representatives.

`k4/one4_brute.py` (written by the referee) reruns the pipeline with `-b`, which makes every profile its own leaf. It
evaluates B₄ʷ-end (b′), and where that fails Corollary S, Lemma F and the fall, on **every (profile, q-first run)
pair** (logs `results/k4_one4_brute_n3.log`, `results/k4_one4_brute_n4.log`, and for n = 5 two independent runs,
`results/k4_one4_brute_n5_referee.log` by the referee and `results/k4_one4_brute_n5.log`, with identical counts):

| n | representatives | (profile, run) pairs | B₄ʷ-end (b′) | else Corollary S | else Lemma F | none of the three |
|---|---|---|---|---|---|---|
| 3 | 120 | 212 | 212 | 0 | 0 | 0 |
| 4 | 4,368 | 8,136 | 8,136 | 0 | 0 | 0 |
| 5 | 116,526 | 248,476 | 246,268 | 1,792 | 416 | **0** |

So the conclusions of §19–§27 hold on every pair at n ≤ 5, with different counts. For example, the per-profile counts
of §22 at n = 3, 4 are 212 and 6,840 profiles (c4check's weighted count), not 120 and 3,660.

Smaller checker notes from the audit:
- `k4/one4_lemma_p.py` sets q's needs to ∅ even when v_q(O) ≤ a_q. Its pair counts therefore include sets O that are not
  instances of Lemma P. The instances are among them, so "0 violations" still covers the lemma.
- `k4/one4_shared_plus.py` does not exclude x = r, which agrees with the corrected Corollary S⁺.
- `k4/one4_other_rot.py` and `k4/one4_rot_owner.py` label as "r" the last needy terminal. On the 104 profiles of §24 it
  coincides with `k4/c4.md`'s r (checked by the referee, and in §25).

**n = 6 sample** (`k4/one4_n6_sample.py`; log `results/k4_one4_n6_sample.log`; inputs
`results/k4_one4_n6_sample_inputs.json.gz`). The sample takes all 26,866 certified n = 6 cores with one 4-good agent
(`results/k4_certs_6_n4_1.json.gz`) and 2,500 random profiles of each: 67,165,000 profiles, seed 20261130. Each profile
is its own leaf, so there is no representative issue.
- 9,397 profiles, in 3,579 cores, have an uncovered q-first run. There are 11,134 distinct runs, all in class
  G1F_nochain. ω reaches 3 (779 runs) and 4 (38 runs).
- **B₄ʷ-end (b′) or a fall with owner k covers all 11,134 runs** (116 need the fall). There are 0 raw_efx0 failures.
- **Lemma D:** the bound holds in all runs, ρ(q) ≤ 2 in all, and the deficit is at most 2.
- **New: |T₀| = 2 in 224 runs**, all with β = 1 and ρ(q) = 2. This is the case §30 cannot exclude.
- **The case split of §30–§32** (B₄ʷ-end with (s2), Corollary P, Corollary S⁺, Lemma F, the fallback) leaves 86 runs:
  - 77 of them are covered by B₄ʷ-end (b′) with an O that uses B_t, like the 720 such runs at n = 5;
  - **9 runs are covered by none of them, and only by the fall.** They come from 9 profiles in 5 cores. All have (s2)
    failing, β = 1, |Q| = 2, Y_r ∈ R_q and ω = 2. The smallest:
    `n=6 m=10 sets=[[0,3,8],[1,4,9],[2,5,9],[3,6,7,8],[4,6,7],[5,8,9]] vals=[[3,4,2],[2,4,3],[2,4,3],[8,4,5,6],[4,3,2],[3,2,4]]
    order=3 0 4 1 2 5 picks=0,9,5,3,4,8 blocks=0,1,1,0,1,1 J=c6 w=2`.
    Here the fall of k = 1 to r with owner k works, and every branch of the case split fails (checked by hand with the
    repository's functions).
- **One pair:** in all 593 runs where (s2) fails and a valid O exists, exactly one exposed leader's pair lies in Q. In
  4 of them β = 0 and that leader is not r, which is new.
- **Caveats:** the sample covers about 0.1% of each core's profiles. Only cores with m ≥ 9 had uncovered runs. Classes
  rarer than about 1 in 10⁴ runs may be missed.

**Consequences.**
- The target statement **C₄¹-Q∀** (§25: B₄ʷ-end or a fall covers every uncovered q-first run) holds on every pair at
  n ≤ 5, and on all 11,134 sampled runs at n = 6.
- The **finer case split** of §30–§32, in which every branch has a structural theorem, is **incomplete at n = 6**:
  - 9 runs need the fall (Theorem Φ with its count checked per run);
  - the case |T₀| = 2, β = 1, ρ(q) = 2 needs its own argument.

So the next proof step is a structural theorem for the fall in the class β = 1, |Q| = 2, Y_r ∈ R_q, (s2) failing, and
an argument for |T₀| = 2.

## 34. The n = 6 hole: Lemma F⁺ and LB⁺'s rotation with ω′ ≤ 0 (2026-11-30; written proofs, not yet refereed)

The 9 n = 6 runs that §33's case split misses all have β = 1 (LB⁺'s bad case), |Q| = 2 equal to k\*'s pair π_{k\*},
Y_r ∈ R_q and ω = 2. In each, some fall of a frozen k whose pick r needs works, and **frees an agent f of B\***. This
section gives two proved repairs that together cover all 9.

**Lemma F⁺ (the fall in the bad case).** Let P be a q-first state with ω ≥ 1, q holding a_q, β = 1 and T₀ ≠ ∅. Let
k ≠ q be frozen with Y_k needed by r. Let P′ be the fall: r takes Y_k, B_r = {Y_r} is released, and k holds
O = R_k ∩ W_r. Suppose:
- **(G-b)** P′ is valid, k is free in P′, and some f ≠ k frozen in P is free in P′;
- **(G-c)** Y_r ∉ O, and some g′ ∈ π_{k\*} ∖ O has v_q(R_q ∩ (W_r ∖ {Y_r, g′})) ≤ v_q(a_q);
- **(G-d)** no agent other than r that is free in P is frozen in P′, and every free agent of P other than r and k that
  is exposed w.r.t. W_r has at most one good of R_x in O.

Then k is a valid owner of P′ (Theorem A₄ˢ(k)).

*Proof.*
1. **Owner k's bundle ranges over W_r.** J′ = (J ∪ {Y_r}) ∖ O, so B′_k ∪ J′ = W_r.
2. **k is an admissible owner.** If |O| = 2, then O = {b_k, c_k} with Y_k = a_k, since a_k ranks above Y_k unless
   Y_k = a_k, and such a good is needed by k and so is not in W_r. A balanced 3-good k has v_k(b_k) + v_k(c_k) >
   v_k(a_k), so O is envy-free. Otherwise |O| ≤ 1 and k is free. Either way A₄ˢ(k) applies to P′.
3. **Exposed agents of P′.** Every agent other than k and r keeps its base, so it is exposed w.r.t. W_r in P′ exactly
   when it is in E_r. r is 3-good: it needs Y_k, while q holds its top. By (V1) in P, r's goods in J rank below Y_r. So
   R_r ∩ (W_r ∖ {Y_r}) holds at most r's third good, which is worth less than Y_k.
4. **Slots.** Let D consist of Y_r, g′, and one good h_x ∈ π_x for each frozen x ∈ E_r ∖ {q, k\*}. Let F″ be the free
   exposed agents. The assignment is:
   - Y_r goes to a terminal t₀ ∈ T₀ (block 0);
   - g′ goes to f, which lies in B\*: its pick was needed in P, and only r's needs shrank, so r needed it, and (B2)
     puts f in r's block;
   - each h_x goes to τ(x), in x's block, which is neither block 0 nor B\*;
   - each agent of F″ uses its own slot. These agents lie in blocks other than block 0 and B\*, whose leaders are q
     and k\*.

   The slots are distinct, none is k's, and by (G-d) each is still a slot of P′. Lemma 2₄ applies to F″ by (G-d). So
   |F″| + |D| ≤ S′ − cap′(k).
5. **Admissibility against W_r ∖ D.**
   - q, by (G-c).
   - k\*: R_{k\*} ∩ (W_r ∖ D) ⊆ π_{k\*} ∖ {g′} plus nothing above its top (Lemma E(i)). That is at most one good.
   - Each frozen x ∈ E_r: by h_x, as in Lemma D.
   - r, by step 3 (Y_r ∈ D).
   - Every other agent is not exposed (monotonicity), and upgraded agents are envy-free. ∎

**Corollary R⁰ (LB⁺'s rotation with ω′ ≤ 0, whatever is exposed).** Let k\* be frozen and 3-good, holding its top,
with {b_k\*, c_k\*} ⊆ W_r. Let k\* → … → r be a need chain, and P′ LB⁺'s rotation: chain agents move up, Y_r is
released, and k\* takes O = {b_k\*, c_k\*}. If ω′ ≤ 0, placing J′ into the slots gives an EFX₀ allocation.

*Proof.* Theorem B₄(a) of `k4/c4.md` makes P′ valid, with O envy-free and no needs. Its proof uses only O ⊆ W, the
chain, and k\* being 3-good and balanced, not the hypothesis that no 4-good agent is exposed. With ω′ ≤ 0 every junk
good fits into a slot. Every bundle then has at most two goods, and Theorem 1′₄ with no owner applies. ∎

So when q is exposed, LB⁺'s rotation still works as long as it leaves no junk for an owner. This is the case Theorem
B₄(c) does not reach (its count assumes no 4-good agent is exposed). The theorems' coverage (`k4/c4check.c -P2`)
therefore misses it.

**Checked** (`k4/one4_fall_bad.py`; logs `results/k4_one4_fall_bad_n3.log`, `results/k4_one4_fall_bad_n4.log`,
`results/k4_one4_fall_bad_n5.log`, and the n = 6 sample `results/k4_one4_fall_bad_n6.log`). The script evaluates
(G-a) to (G-d) exactly, and confirms owner k with Theorem Φ's exact owner test (`k4/one4_fall.falls`, raw_efx0). For
Corollary R⁰ it builds the completion with no owner and runs raw_efx0.

| n | uncovered q-first runs | Lemma F⁺ holds | Corollary R⁰ holds | violations |
|---|---|---|---|---|
| 3 | 120 | 0 | 0 | 0 |
| 4 | 4,368 | 0 | 0 | 0 |
| 5 | 116,526 | 1,326 | 19,162 | 0 |
| 6 (sample) | 11,134 | 491 | 4,013 | 0 |

**The 9 hole runs of §33:** Corollary R⁰ covers all 9, and Lemma F⁺ covers 7 of them. In the other 2, the working fall
is that of k\* itself, which is exactly LB⁺'s rotation.

**Updated status of the case split (n ≤ 6 data).** Every uncovered q-first run, on all pairs at n ≤ 5 and on the
n = 6 sample, is covered by a written theorem whose remaining hypotheses are checked per run. The theorems are
B₄ʷ-end (through (s2), or through (b′) directly, as for the runs whose O uses B_t), Corollary P,
Corollary S (or S⁺), Lemma T, Lemma F, Lemma F⁺ and Corollary R⁰.

**Open:**
- deriving the per-run hypotheses: ω′ ≤ 0 in Corollary R⁰, (G-b) to (G-d), (T-c), and (F-b) to (F-d);
- the case |T₀| = 2 with β = 1.

## 35. Corollary S⁺⁺: the branch "(s2) fails, three junk goods" is closed; and #T₀ ≥ 2 gives (s1′) (2026-11-30; written proof, not yet refereed)

Notation as in §29–§31, with Q = R_q ∩ J. Call O ⊆ Q *valid* if v_q(O) > v_q(a_q). Let 𝒫 be the set of pairs
{b_x, c_x} ⊆ Q of 3-good agents x ≠ q holding their tops. For a valid O ⊆ J, (s2) of §20 fails exactly when O
contains a pair of 𝒫. Such an x is off q's chain, keeps its base, and is threatened by W_t ⊇ Q, since Q has a third
good and x is balanced.

**Remark (#T₀ ≥ 2).** If q's block has two terminals besides r, then (s1′) holds for every need chain from q to a
terminal t ∈ T₀, by its second alternative: block 0 has a terminal other than t and r. So the count lemma (§20) applies
whenever (s2) does. On the n = 6 sample, all 224 runs with #T₀ = 2 have (s2) holding (log
`results/k4_one4_splusplus_n6.log`), so they are covered.

**Corollary S⁺⁺.** Let P be a q-first state with ω ≥ 1 in which q holds a_q, is frozen and exposed, and has no need
chain to r. Suppose |Q| = 3, some O ⊆ Q is valid, and every valid O contains a pair of 𝒫. Then owner r is valid.

*Proof.* As in Corollary S⁺:
- |Q| = 3 gives R_q = {a_q} ∪ Q and B_r ∩ R_q = ∅;
- T₀ ≠ ∅;
- every holder x ≠ r of a pair of 𝒫 lies in E_r, and is therefore a leader of its own block (Lemma E(i)).

Distinct pairs have distinct holders. There are three cases.
1. **|𝒫| = 1, pair P.** Every valid O contains P. This is Corollary S⁺ (§31): through Theorem S⁺ with g = b_x if P has
   a holder x ≠ r, and through Lemma D if r is its only holder.
2. **|𝒫| = 2, pairs P₁ ≠ P₂.** Inside a 3-set they meet in one good g, and P₁ ∪ P₂ = Q. The set Q ∖ {g} contains
   neither pair, so it is not valid: v_q(Q ∖ {g}) ≤ v_q(a_q). At least one of the two holders, x, is not r, and
   g ∈ π_x. Theorem S⁺ applies with (x, g).
3. **|𝒫| = 3, every 2-subset of Q is a pair.** If some g ∈ Q has v_q(Q ∖ {g}) ≤ v_q(a_q), then g lies in two pairs,
   one of them held by some x ≠ r, and Theorem S⁺ applies. Otherwise take D_q = Q ∖ {h} for any h ∈ Q:
   - q sees at most one good of R_q in W_r ∖ D_q, so it is safe;
   - D_q meets every pair, since two 2-subsets of a 3-set intersect, so every holder is protected by D_q.

   Count with Lemma D's assignment. There are at least three holders. At most one is r, and at most one is k\* in the
   bad case. So at least one holder x₀ has a slot of its own in Lemma D's assignment, which it no longer needs. The
   two goods of D_q take t₀ ∈ T₀ and that slot. If β = 1 and k\* is not a holder, then at least two holders other than
   r have slots, and k\*'s good takes the second one. Everything else is as in Lemma D, so demˢ(r) ≤ S − cap(r). ∎

**Checked** (`k4/one4_splusplus.py`; logs `results/k4_one4_splusplus_n3.log`, `results/k4_one4_splusplus_n4.log`,
`results/k4_one4_splusplus_n5.log`, `results/k4_one4_splusplus_n6.log`). The hypotheses hold in 756 uncovered runs at
n = 5 and 90 on the n = 6 sample. All of them have |𝒫| = 1, so cases 2 and 3 are proved but not exercised. Owner r is
certified by A₄ˢ(r) in every one, with 0 violations.

**The case split, as it now stands.** For an uncovered q-first run (q frozen and exposed, no chain to r):
1. **Some valid O ⊆ Q.**
   - **(s2) holds:** the count lemma gives B₄ʷ-end. Here (s1′) comes from its proof when #T₀ = 1, and from the remark
     when #T₀ ≥ 2.
   - **(s2) fails, |Q| = 3:** Corollary S⁺⁺. **Structural: no per-run hypothesis.**
   - **(s2) fails, |Q| = 2:** then Q is the single pair of 𝒫.
     - At ω = 1, Corollary P applies when #T₀ = 1. That holds when β = 0 (§30), and when β = 1 and Y_r ∉ R_q (then
       ρ(q) = 1).
     - At ω ≥ 2, Lemma T (x = r), Lemma F⁺ or Corollary R⁰ (x ≠ r, β = 1) apply, with hypotheses checked per run.
   - **Some O uses B_t:** B₄ʷ-end (b′), checked per run.
2. **No valid O (F-a):** Lemma F, with (F-b) to (F-d) checked per run.

**Open:**
- the per-run hypotheses above;
- #T₀ = 2 with (s2) failing, which no data shows;
- |Q| = 2 at ω = 1 with β = 1, Y_r ∈ R_q and #T₀ = 2, which no data shows.

## 36. Lemma F′: the fall when q's junk alone does not beat a_q, with Lemma D's count (2026-11-30; written proof, not yet refereed)

Lemma F (§27) needs two per-run hypotheses:
- (F-b): no agent other than q, r and k is threatened by J;
- (F-d): a slot remains after the fall.

Running Lemma D's assignment on the fallen state removes both. Notation as in §29; O = R_k ∩ W_r.

**Lemma F′.** Let P be a q-first state with ω ≥ 1, q holding a_q, and T₀ ≠ ∅. Suppose:
- **(H-a)** v_q(R_q ∩ J) ≤ v_q(a_q);
- **(H-b)** r holds a pick Y_r. Some frozen k ≠ q, whose pick r needs, has Y_r ∉ O. The fall P′ (r takes Y_k, Y_r is
  released, k holds O) is valid, k is free in P′, and no agent other than r that is free in P is frozen in P′;
- **(H-c)** every exposed 3-good agent x ≠ q, k has π_x ⊄ O, and every free exposed agent x ≠ k has at most one good
  of R_x in O;
- **(H-d)** if β = 1, some agent f ≠ k that is frozen in P is free in P′.

Then k is a valid owner of P′, by Theorem A₄ˢ(k).

*Proof.*
1. **Range and admissibility of the owner.** B′_k ∪ J′ = W_r, since J′ = (J ∪ {Y_r}) ∖ O. As in Lemma F⁺ (§34), O is
   one good, or O = {b_k, c_k} with Y_k = a_k and O envy-free, so A₄ˢ(k) applies.
2. **Exposed agents.** Every agent other than k and r keeps its base, so it is exposed in P′ (w.r.t. W_r) exactly when
   it is in E_r. r is 3-good, since it needs Y_k while q holds its top. Its goods in J rank below Y_r, so
   R_r ∩ (W_r ∖ {Y_r}) holds at most one good, worth less than Y_k.
3. **The kept-out set and the slots.** Let D = {Y_r} ∪ {h_x : x ∈ E_r ∖ {q, k} frozen}, with h_x ∈ π_x ∖ O, which
   exists by (H-c). Let F″ be the free agents of E_r ∖ {k}. Assign distinct slots of agents other than k:
   - Y_r goes to t₀ ∈ T₀ (block 0);
   - h_x goes to τ(x) for x ∉ B\*, in x's block, which is neither block 0 nor B\*;
   - for x = k\* outside the bad case, h_x goes to the end t′ ≠ r of a need chain from k\*;
   - in the bad case, h_x goes to f from (H-d). f lies in B\*: its pick was needed in P, and only r's and k's needs
     change, both in B\* by (B2). B\* is not block 0, since k\* ≠ q;
   - each agent of F″ uses its own slot. These agents lie in blocks led by exposed agents, so not block 0, and not B\*
     when k\* is frozen.

   By (H-b), all these agents are still free in P′. So |F″| + |D| ≤ S′ − cap′(k).
4. **Admissibility against W_r ∖ D.**
   - **q:** R_q ∩ (W_r ∖ D) ⊆ R_q ∩ J, since Y_r ∈ D and O ⊆ J. It is worth at most a_q by (H-a).
   - **Frozen x ∈ E_r:** R_x ∩ (W_r ∖ D) ⊆ {b_x, c_x} ∖ {h_x} (Lemma E(i)).
   - **F″:** Lemma 2₄, using (H-c).
   - **r:** by step 2.
   - **Everyone else:** not exposed (monotonicity); upgraded agents are envy-free. ∎

**Checked** (`k4/one4_fall_gen.py`; logs `results/k4_one4_fall_gen_n4.log`, `results/k4_one4_fall_gen_n5.log`,
`results/k4_one4_fall_gen_n6.log`). The script evaluates (H-a) to (H-d) exactly. Wherever they hold, it confirms
owner k with Theorem Φ's exact owner test (`k4/one4_fall.falls`, raw_efx0). 0 violations. On the uncovered q-first runs
with (H-a), that is, with no valid O ⊆ J:

| | n = 5 (928 runs) | n = 6 sample (91 runs) |
|---|---|---|
| Lemma F′ holds | 732: 576 of them otherwise only B₄ʷ-end through B_t, 156 also Lemma F | 76: 63 / 13 |
| (H-b) fails, Lemma F holds | 52 | 1 |
| (H-d) fails, B₄ʷ-end (b′) through B_t holds | 144 | 14 |

(At n ≤ 4, no uncovered run has (H-a).) Every (H-a) run is covered by Lemma F′, Lemma F or B₄ʷ-end (b′). Lemma F′
replaces the exposure and slot conditions of Lemma F by validity and slot preservation of the fall, and covers 79% of
the branch at n = 5.

## 37. The branch "no valid O ⊆ J": its structure, and a failed alternative (2026-11-30; evidence and one remark)

**Remark (proved).** In an uncovered q-first run where no O ⊆ R_q ∩ J is worth more than a_q, **Y_r ∈ R_q**. q is
exposed w.r.t. W_r = J ∪ B_r, and if B_r ∩ R_q = ∅, then R_q ∩ W_r = R_q ∩ J is worth at most a_q, so q would not be
threatened.

**Structure on the data** (all 928 lazy representatives at n = 5 and all 91 runs of the n = 6 sample, `k4/one4_fall_gen.py`
together with a scratch tally of the features). Every run has Y_r ∈ R_q and r needy, and falls in one of two
subclasses:

| subclass | R_q | β | covered by | n = 5 | n = 6 |
|---|---|---|---|---|---|
| B1 | a_q, Y_r, Y_{t₀}, one junk good (\|Q\| = 1) | 1 | Lemma F′ / B₄ʷ-end through B_{t₀} | 576 / 144 | 63 / 14 |
| B2 | a_q, Y_r, two junk goods (\|Q\| = 2), Y_{t₀} ∉ R_q | 0 | Lemma F′ / Lemma F | 156 / 52 | 13 / 1 |

In B1, the rotation of q (B₄ʷ-end) uses t₀'s pick in its base O. That is the only place in the case split where O
needs B_t.

**A failed alternative** (`attempts/k4-one4-owner-t0-novalid.md`). Making t₀ the owner in B2 fails. Releasing t₀'s
pick exposes frozen agents of q's block whose pair contains it, and they need more kept-out goods than the slots that
become free. So the fall of k is the right move for B2.

**Open in this branch:**
- deriving the hypotheses of Lemma F′ (a suitable k, validity, no new freeze);
- for B1, deriving (b′) of the rotation through B_{t₀} when Lemma F′'s (H-d) fails.

## 38. Lemma B: rotating q through t₀'s pick; it covers subclass B1 (2026-11-30; written proof, not yet refereed)

In subclass B1 of §37 (|Q| = 1, Y_{t₀} ∈ R_q, β = 1), the rotation of q must use t₀'s pick in its base. Then q is the
owner, so **r's slot is free**, and it absorbs k\*'s kept-out good. That is the whole count.

**Lemma B.** Let P be a q-first state with ω ≥ 1 in which q holds a_q, is frozen and exposed, and has no need chain to
r. Use the notation of §29. Suppose:
- **(B-a)** T₀ = {t₀};
- **(B-b)** O := R_q ∩ W_{t₀} contains Y_{t₀}, has at most one good of J, and v_q(O) > v_q(a_q);
- **(B-c)** every agent x ∉ U, x ∉ {q, t₀}, threatened by W_{t₀} = J ∪ B_{t₀} with its base lies in E_r.

Rotate q along a need chain q → … → w → t₀ in which Y_w is needed by t₀ alone. Such a chain exists by the proof of
(s1′), since T₀ = {t₀}. Then q, holding the base O, is a valid owner (Theorem B₄ʷ-end with (b′)).

*Proof.*
1. **The rotated state.** It is valid, with NA′ ⊆ NA (B₄ʷ-end, step 1). t₀ ∈ T′, and q's bundle is
   X_q = O ∪ (J′ ∖ C′) with J′ = W_{t₀} ∖ O = J ∖ O.
2. **Who is exposed in P′.**
   - An agent off the chain keeps its base, so if it is exposed in P′ it is threatened by W_{t₀} in P. By (B-c) it
     then lies in E_r.
   - A chain agent, t₀ included, has a better base in P′. If it were exposed in P′ it would be threatened by W_{t₀}
     in P, so it would lie in E_r and hold its top (Lemma E(i)). But a chain agent needs its predecessor's pick, so it
     does not hold its top.
   - So E′ ⊆ E_r. Each x ∈ E′ is a 3-good leader holding a_x, with {b_x, c_x} ⊆ W_r ∩ W_{t₀} = J (Y_r ≠ Y_{t₀}).
   - r is not in E′: an exposed 3-good agent holds its top, and r ∉ E_r.
3. **Kept-out goods and slots.** O ∩ J has at most one good g. For each frozen x ∈ E′ take h_x ∈ {b_x, c_x} ∖ {g}
   in J′. Assign the slots:
   - h_x goes to τ(x) for x outside B\*, in x's block, which is neither block 0 nor B\*. The rotation is inside
     block 0, so τ(x) keeps its pick and stays free (NA′ ⊆ NA);
   - for x = k\*, h_x goes to **r's slot**. r is a terminal off q's chain (no chain to r), so it keeps its pick and is
     free in P′;
   - a free x ∈ E′ uses its own slot, by Lemma 2₄. |O ∩ R_x| ≤ 1, since x's pair lies in J and Y_{t₀} is not x's top.

   These slots are distinct, and none is q's. So |C′| ≤ S′.
4. **Conclusion.** Every x ∈ E′ sees at most one good of {b_x, c_x} in X_q, so it is not threatened. That is (b′), and
   Theorem B₄ʷ-end applies. ∎

**Checked** (`k4/one4_rot_t0.py`; logs `results/k4_one4_rot_t0_n3.log` … `results/k4_one4_rot_t0_n5.log` and
`results/k4_one4_rot_t0_n6.log`). The script evaluates (B-a), (B-b) and (B-c) exactly. It builds the proof's
completion (free exposed agents' slots first, then the goods h_x, k\*'s into r's slot, the rest to q) and checks it
with raw_efx0.
- The hypotheses hold in **720 runs at n = 5 and 77 on the n = 6 sample**. These are exactly the runs of subclass B1.
- Every completion is EFX₀. There are 0 proof failures.

**The branch "no valid O ⊆ J" now:**
- **B1:** Lemma B, with (B-b) and (B-c) checked per run;
- **B2:** Lemma F′ (§36) or Lemma F (§27).

## Next steps (proof, kill rule 3 bursts per sub-idea)

Done so far: Ω⁺, Ψ⁺ (§2) and Ψᵘ (§4) from the smallest residual runs; re-rooting (§5) and first insertions (§6) for the
q-frozen runs; Ψ⁺⁺ (§2), Ψᴿ (§7), Ψ⁰ (§8), Ψᵈ (§9), Δ (§10) and Ψᶠ with the weak (Ψ2) and Ψᵘ under (R\*) (§11)
for the n = 4 runs with only a key step.

1. **The 28 n = 4 runs with no written move** (§13 recount), all key-only with q frozen: 8 with (i)/(ii) of B₄ʷ failing
   and 20 with no chain to r. Most have a free chain agent before the last. n = 3 is fully covered (§13).
2. **The 20,429 n = 5 runs with no written move** (§12), led by q frozen with (i)/(ii) failing (9,684). Start from
   the smallest run of each class in `results/k4_one4_coverage_n5_sec13.log`.
3. **Exhaustiveness** (§14–§15): the entry lemma gives a terminal t that needs a good in every uncovered run, and
   inserting some entry lowers the key in 100% (n = 3) and 99.8% (n = 4) of them. Next: prove the entry-move lemma of
   §15 by bounding the new needed goods of the cascade that t starts, in the released/new count. Start with the main
   case t = r (the last needy terminal) under (R), where the cascade is one alternating sequence (§15). (R) alone covers
   only 19.6% of that case (`attempts/k4-entry-move-R-only.md`). The iterated route of §16 (monotonicity plus a
   tie-breaking potential) is refuted at n = 5 (`attempts/k4-entry-move-monotone.md`).
   **Second route (§17–§18):** with q inserted first, a proved structure lemma leaves only (Tb) and G1F_nochain. One
   repair (rotate q to a chain end t, q taking a suitable O) covers every such run at n ≤ 4, and all but 16 of a
   25,216-run n = 5 sample. **Theorem B₄ʷ-end** (§19) proves the repair under a count hypothesis that holds in every
   uncovered q-first run at n ≤ 4 and in 25,024 of the 25,216 sampled at n = 5 (corrected checker, §19). §20 proves
   the count from (s1′), (s2), (s3); (s1′) and (s3) always hold, and (s2) holds in 4,104 of the 4,368 n = 4 runs (the
   rest go through the two-junk fallback, §21). So every q-first run at n ≤ 4 is covered by proved statements, each
   checked per run. Next: prove "(s2) or fallback" in general, handle the n = 5 runs covered by neither (192 of 25,216
   sampled), then (Q-Tb).
   **§38:** Lemma B (rotating q through t₀'s pick; r's slot takes k\*'s good) covers all of subclass B1 (720 n = 5
   runs, 77 n = 6), with (B-b), (B-c) checked per run.
   **§36:** Lemma F′ (the fall in the no-valid-O branch with Lemma D's count) drops Lemma F's exposure and slot
   hypotheses and covers 79% of that branch at n = 5; with Lemma F and B₄ʷ-end through B_t it covers the rest.
   **§35:** Corollary S⁺⁺ closes the branch "(s2) fails with three junk goods" structurally (one, two or three pairs
   inside q's junk), and #T₀ ≥ 2 gives (s1′); the remaining per-run hypotheses are in the |Q| = 2, ω ≥ 2 branch, the
   (F-a) branch, and B₄ʷ-end through B_t.
   **§34:** Lemma F⁺ (the fall in the bad case) and Corollary R⁰ (LB⁺'s rotation with ω′ ≤ 0 whatever is exposed)
   cover the 9-run n = 6 hole; every sampled run is now covered by a written theorem, with per-run hypotheses left.
   **§33:** referee report (two errors, both repaired: Lemma S needs x ≠ r, Corollary S⁺ needed the x = r case; the
   |T₀| = 1 claim holds only for β = 0) and corrected counts (every count was of c4check leaf representatives; with -b
   every (profile, run) pair at n ≤ 5 is covered). n = 6 sample: C₄¹-Q∀ holds on all 11,134 sampled runs, but the case
   split has a 9-run hole (only the fall covers it) and the case |T₀| = 2.
   **§32:** Lemma T (owner t₀ when r's own pair is q's junk) covers the 444 runs of the open case |Q| = 2 at ω ≥ 2;
   left: (T-c) and the pair being r's, the unique pair at |Q| = 3, and Lemma F's hypotheses.
   **§31:** Theorem S⁺ (one good protects q and any exposed leader; no condition on the rest, T₀ supplies the slot)
   and Corollary S⁺, which derives all of class F2 from the structure. Open: |Q| = 2 at ω ≥ 2, the unique pair, and
   Lemma F's hypotheses.
   **§30:** Lemma P (a two-good rotation of q lowers ω) and Corollary P (at ω = 1, B₄ʷ-end applies through the
   fallback whenever a two-good valid O exists); with Lemma D, |T₀| = 1 is explained. Open in the case split: (s2)
   failing at ω ≥ 2, and the hypotheses of Lemma F and Corollary S.
   **§29:** Lemma D: owner r's deficit is at most max(0, ρ(q) − |T₀|) + β, so an uncovered q-first run is (U1) q
   needs more kept-out goods than block 0 has terminals besides r, or (U2) LB⁺'s bad case; on the data |T₀| = 1 and
   ρ(q) ≤ 2 always.
   **§28:** Theorem A₄ˢ(o) (A₄⁺(o) with one joint kept-out set) matches the exact owner test for r on all uncovered
   q-first runs at n ≤ 5, and A₄⁺(r) misses every such run by exactly one or two slots. Next: prove that the agents
   other than q fit, apart from the bad case.
   **§27:** Lemma F (the fall when q needs Y_r: owner bundle J, Y_r into a slot) covers all of (F1). Every uncovered
   q-first run at n ≤ 5 is now covered by B₄ʷ-end, Corollary S or Lemma F, each checked per run.
   **§26:** Lemma S (one kept-out good protects q and a leader) covers all of (F2); what remains is (F1) (the fall)
   and deriving each count from the structure of P.
   **§25:** per run, every uncovered q-first run at n ≤ 5 is covered by B₄ʷ-end or by a fall (target statement
   C₄¹-Q∀); the 796 n = 5 runs that need the fall split into (F1) Y_r-dependent and (F2), where owner r is exactly
   valid but the theorems' count is too coarse.
   **§24:** Theorem Φ, the fall of a frozen k ≠ q whose pick r needs, covers the 104 n = 5 profiles §22 left. So every
   profile at n ≤ 5 has a q-first run covered by a written theorem, checked per run. Next: derive (c′) for the fall
   from the accounting lemma of §24, and show that a fall is available whenever q's rotation fails its count.
4. **Derive (R)** for Ψᵘ and Ψᴿ from conditions on P, as Lemmas Ω and Ψ derive theirs from (H4) and (H5′).
5. **Turn the re-rooting of §5 into a lemma**, with its B₄ʷ hypotheses derived.
6. Each proved move goes into this file with its coverage numbers. The target is a set of moves covering every
   residual class, followed by a proof that the classes are exhaustive.
