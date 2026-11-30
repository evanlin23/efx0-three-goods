# Owner t₀ in the branch where q's junk alone does not beat a_q: fails (2026-11-30)

**Goal.** Cover the branch of `k4/one4.md` §36 (no valid O ⊆ J, "(H-a)") without the fall. The idea came from its
subclass B2: there |Q| = 2, t₀'s pick is not a good of q, and β = 0.

**Idea tried (Lemma T′).** Make the terminal t₀ of q's block the owner, instead of r. If B_{t₀} ∩ R_q = ∅ and
v_q(R_q ∩ J) ≤ v_q(a_q), then q is not even threatened by W_{t₀} = J ∪ B_{t₀}, so q needs no kept-out good. r becomes
an ordinary terminal, and its slot is free. Lemma D's assignment then covers everyone else, provided:
- (T′-b) no agent is threatened through t₀'s pick unless it was already exposed w.r.t. W_r;
- (T′-c) if β = 1, r itself is not exposed w.r.t. W_{t₀}.

**Why it fails.** (T′-b) fails in every B2 run: 208 lazy representatives at n = 5, and 14 runs of the n = 6 sample.
Releasing t₀'s pick into the owner's bundle exposes **frozen agents of q's block** whose lower pair contains Y_{t₀}.
Each needs its own kept-out good, and the freed slot of r pays for at most one.
- Owner t₀ is valid by the sharper A₄ˢ(t₀) count in only 4 of the 14 n = 6 runs.
- In subclass B1 (|Q| = 1), t₀'s pick is a good of q, so (T′-a) fails outright: 720 representatives at n = 5, and 77
  n = 6 runs.

**Smallest failing configuration** (n = 5, m = 8; the run of §22): sets [[0,2,3,4],[1,6,7],[2,5,6],[3,5,7],[4,6,7]],
vals [[2,7,4,8],[2,4,3],[2,3,4],[2,4,3],[4,2,3]], order (0,4,1,3,2), picks (4,6,2,5,7), one block, J = {0,1,3}, ω = 1.
Here t₀ = 4, with pick 7. With owner t₀, agents 1 (holding 6, pair {7, 1}) and 3 (holding 5, pair {7, 3}) become
exposed. Both are frozen, and there is one slot for the two of them.

**What works instead.** The fall of k (Lemma F′, §36, and Lemma F, §27) covers all of B2.

    python3 k4/one4_owner_t0b.py results/k4_certs_5_n4_1.json.gz     # results/k4_one4_owner_t0b_n5.log
    python3 k4/one4_owner_t0b.py --n6                                  # results/k4_one4_owner_t0b_n6.log
