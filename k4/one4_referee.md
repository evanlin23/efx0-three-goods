# Referee report on `k4/one4.md` §17–§31

Referee: an independent agent session, 2026-11-30. I checked every item against the definitions of `k4/lb4.md` §0–§2
(pre-allocations, (V1), (V2), frozen and free agents, cap, completions, (OC₄), Theorem 1′₄, Lemma 2₄), `k4/c4.md`
§1–§4c (threatened(), E_r, r, W, (A1)–(A4), need chains, τ(x), Lemma E, A₄, B₄, Lemma R, B₄ʷ, A₄ᵀ, A₄⁺),
`k4/c4one.md` §5 (A₄⁺(o)) and `proofs/lb_last_step.md` §1 ((I1)–(I3), (B1), (B2)). I read the nine checker scripts,
`k4/one4_qfirst.py`, the parts of `k4/c4check.c` they rely on (`-X -Y -P2 -i20 -Q -K`, `report()`, the lazy type-set
split, `-b`), and re-ran them. I did not edit any repository file other than this one.

Scratch scripts (not committed) are in
`/tmp/claude-0/-home-user/a0d763ef-30c3-5e18-a14c-97622129678b/scratchpad/referee/`:
- `brute_runs.py` and `brute_n5.py` re-run the q-first pipeline in `c4check -b` mode;
- `harness.py` and `checks.py` are an independent implementation of the definitions. They test every lemma of
  §17–§31 on random q-first states. These are not uncovered runs of cores: n = 3–6, random sets, generic real values;
- `explicit.py` holds the explicit instances quoted below.

## Summary

| item | verdict |
|---|---|
| §31 Corollary S⁺ | **error in the proof** (one step fails when x = r; the statement is true, with a short repair) |
| §26 Lemma S | **error in the statement** (false for x = r; harmless for Corollary S) |
| §30 the claim \|T₀\| = 1, and its use for Corollary P | **gap** (wrong theorem cited for β = 0; unproved for β = 1, though it narrows to the single case β = 1, ρ(q) = 2, \|T₀\| = 2) |
| §20 count lemma, "(s1′) and (s3) always hold", Corollary | **gap** (precision: (s1′) holds for *some* chain to t, not for the given one) |
| §24 fall-accounting lemma | **gap** (minor: Y_r = none is not covered; item 4 is not a precise statement) |
| §29 Lemma D | correct (one sentence assumes q ∈ F; harmless) |
| §30 Lemma P, Corollary P | correct as stated |
| §31 Theorem S⁺ | correct ("contains Corollary S" is imprecise) |
| §24 Theorem Φ | correct |
| §27 Lemma F | correct |
| §28 Theorem A₄ˢ(o) | correct |
| §21 two-junk fallback | correct |
| §19 Theorem B₄ʷ-end with (b′) | correct (S′ should be defined explicitly) |
| §17 q-first structure lemma | correct |

**Checkers.** Two findings matter.
- "Uncovered q-first runs" are **one representative profile per leaf** of `c4check`'s lazy type-set split, not all
  (profile, run) pairs. Every per-run count in §17–§31 and every per-profile count in §22–§24 counts leaf
  representatives. In brute-force mode (`-b`) the true numbers are much larger:

  | n | representatives (as reported) | (profile, run) pairs |
  |---|---|---|
  | 3 | 120 | 212 |
  | 4 | 4,368 | 8,136 |
  | 5 | 116,526 | 248,476 |

  §22's profile counts at n = 3, 4 are 212 and 6,840, not 120 and 3,660. Re-run on all pairs, the conclusions
  survive. At n ≤ 4, B₄ʷ-end (b′) holds on every pair. At n = 5, every pair is covered by B₄ʷ-end (b′), Corollary S or
  Lemma F. But the repository's logs do not establish this; my brute-force re-run does.
- No checker gives a vacuous "0 violations". Three test a slightly different condition than the text:
  `one4_lemma_p.py` (q's needs), `one4_shared_plus.py` (x = r not excluded), and `one4_other_rot.py` /
  `one4_rot_owner.py` (their "r" is the last needy terminal). Details are in the checker section.

**Independent random test** (section "Independent test" at the end). `checks.py` ran 630,419 random q-first states:
- half with LB's P-step key, half with random P-step order;
- n = 3–6, not cores.

No proved statement of §17–§31 is violated. The x = r cases of Lemma S and Corollary S⁺ show up at once. In 53 of the
67 states satisfying Corollary S⁺'s hypotheses, the witness found was x = r, and in 44 of those Theorem S⁺ (iii) had no
witness at all.

---

## 1. §31 Corollary S⁺: error in the proof (the statement survives)

*Statement* (`k4/one4.md` l. 1993). In a q-first run with q frozen and exposed and no need chain to r, suppose
|Q| = 3, some O ⊆ Q is worth more than a_q, and for some 3-good x holding its top, {b_x, c_x} lies inside every such
O. Then owner r is valid.

*Failing step* (l. 2000): "(iii) with g = b_x: … **x ∈ E_r**, because W ⊇ Q contains b_x, c_x and a third good, and x
is balanced". E_r excludes r by definition (`k4/c4.md` §2), and the hypotheses allow x = r: r is 3-good, may hold its
top, and may have b_r, c_r ∈ Q. Then E_r may contain no 3-good agent other than q, and Theorem S⁺ (iii) fails.

*Explicit instance* (`explicit.py`, instance 1; integer values, q = agent 0):
- sets: R₀ = {0, 1, 2, 3}, R₁ = {0, 4, 5}, R₂ = {5, 1, 2};
- values: v₀ = (10, 6, 5, 3), v₁ = (4, 3, 2), v₂ = (4, 3, 2), in the listed order;
- run: q is inserted and takes 0. Agent 1 has lost 0, so a P-step: it takes 4. Agent 2 is inserted (block 1) and
  takes 5;
- no upgrades; J = {1, 2, 3}, q frozen (agent 1 needs 0), r = 2, ω = 1;
- need chains from q: only q → 1, and 1 ≠ r.

Q = {1, 2, 3}. The valid O are {1, 2} and {1, 2, 3}; both contain {b_r, c_r} = {1, 2}. So the hypotheses of Corollary
S⁺ hold with x = r. But E_r = {q}, so Theorem S⁺ (iii) has no witness and the written proof does not apply.

The conclusion still holds: owner r is valid, with demˢ(r) = 1 = S − cap(r). The completion
({0}, {1, 4}, {2, 3, 5}) passes `k3algo.raw_efx0`.

*Repair* (two lines). If x = r, then r holds its top with b_r, c_r ∈ J. So r was processed in an insertion step
((I3)) and leads B\*, so k\* = r ∈ T and β = 0. D = {b_r} protects q, since R_q ∩ (W ∖ {b_r}) = Q ∖ {b_r} is worth at
most a_q, so ρ(q) ≤ 1 ≤ |T₀|. Lemma D then gives deficit ≤ 0.

The same assignment bounds A₄⁺(r)'s demand (see §3 below), so in an *uncovered* run x ≠ r automatically. That is why
the checkers never met the case. But the corollary is stated for all q-first runs with q frozen, exposed and no chain
to r. In random states the x = r case is the common one: 53 of the 67 states satisfying the hypotheses. In 44 of the
53, Theorem S⁺ (iii) has no other witness. In all 67 the conclusion held (owner r valid).

*Also*: "Theorem S⁺ contains Corollary S" (l. 2003) holds only in q-first states with T₀ ≠ ∅. Corollary S assumes
neither, and has S − cap(r) ≥ 1 instead. Theorem S⁺ itself is correct (§10 below).

## 2. §26 Lemma S: error in the statement (x = r), harmless for Corollary S

*Statement* (l. 1658). It lets x be any 3-good agent holding its top with b_x, c_x ∈ J. The proof of the x part
(l. 1670) says "a_x is x's base, so a_x ∉ W". That fails when x = r, since B_r ⊆ W. The conclusion "x is not
threatened by W ∖ {g}" is then false.

*Counterexample.* Instance 1 of §1, with x = r = 2 and g = 1. All hypotheses hold: q holds 0; B_r ∩ R_q = ∅;
b_r, c_r ∈ J; v_q(Q ∖ {1}) = 8 ≤ 10. But W ∖ {1} = {2, 3, 5}, and agent 2 holding {5} values (W ∖ {1}) ∖ {3} at
4 + 2 > 4. So agent 2 is threatened (`explicit.py` prints `True`). In the random test the x conclusion failed with
x = r in 68,436 of the 147,682 (state, x, g) triples that satisfy Lemma S's hypotheses. It never failed with x ≠ r,
and the q conclusion never failed.

*Impact.* None on Corollary S: its hypothesis "the exposed agents are exactly q and x" forces x ≠ r, and the owner is
never threatened. *Fix:* add "x ≠ r" to Lemma S. Its x part could also be dropped: it is Lemma E(i)'s one-line
argument.

## 3. §30 "|T₀| = 1" and its use for Corollary P: gap

*Statement* (l. 1929–1932): "If β = 0 and ρ(q) ≤ |T₀|, Lemma D makes owner r valid. So in an uncovered run with β = 0
and ρ(q) ≤ 2, |T₀| = 1."

*Gap 1 (wrong theorem cited).* "Uncovered" means not covered by A₄, B₄, B₄ʷ, A₄ᵀ, **A₄⁺(o)**. That is the definition
of §17, and `c4check -P2` implements it. Lemma D certifies owner r through **A₄ˢ(r)**, which is not part of that
definition. So "owner r valid by A₄ˢ" does not contradict "uncovered", and the inference does not follow as written.

*Repair:* Lemma D's assignment shares no good, so it bounds A₄⁺(r)'s demand as well:
- each agent of E_T ∖ {q} gets its own slot;
- each frozen 3-good exposed leader gets one distinct slot (τ(x), t′, or none when β = 1);
- q gets ρ(q) units, of which up to |T₀| have slots of T₀. If q is free, its A₄⁺ demand is 1, and its own slot lies
  in T₀.

So Σ dem(x) − (S − cap(r)) ≤ max(0, ρ(q) − |T₀|) + β as well. With β = 0 and ρ(q) ≤ |T₀| the run is then covered by
A₄⁺(r) itself, and the conclusion follows. I checked this bound on all 200,133 random states with ω ≥ 1: no
exception.

ρ(q) ≤ 2 always holds (`k4/c4.md` §4c), so the "ρ(q) ≤ 2" of §29 "Next" item 2 needs no explanation.

*Gap 2 (β = 1).* The argument says nothing when β = 1. Yet the case split uses Corollary P, whose hypothesis is
|T₀| = 1, in the rows "β = 1, |Q| = 2, ω = 1" and "β = 1, |Q| = 3, ω = 1, a two-good valid O exists" (l. 1947–1948,
l. 1957, and §31's case split, "Otherwise, a two-good valid O at ω = 1 gives Corollary P").

With β = 1 and |T₀| ≥ 2, Lemma D as stated only gives deficit ≤ 1, so such runs are not excluded. The (s1′)
construction then does not keep the chain end a terminal: two terminals of block 0 may both need Y_w, so Lemma P does
not apply. For β = 1, |T₀| = 1 rests on the n ≤ 5 data only (§29's table). The case split should list "β = 1 and
|T₀| ≥ 2" as open, or prove |T₀| = 1 there.

*The gap can be narrowed.* Lemma D's own proof gives more than its statement. The T₀ slots that q's D_q leaves unused
lie in block 0, so no other assignment uses them, and k\*'s unslotted good (the β = 1 case) can take one. Theorem S⁺'s
proof does exactly this. Hence deficit ≤ **max(0, ρ(q) + β − |T₀|)**, for demˢ(r) and for A₄⁺(r)'s demand. I checked
this on 106,869 random states with ω ≥ 1, both P-step rules: no exception. Since uncovered runs have this quantity
≥ 1, and ρ(q) ≤ 2:
- β = 0 gives |T₀| = 1 (and ρ(q) = 2);
- β = 1 and ρ(q) = 1 gives |T₀| = 1;
- the only unproved case is **β = 1, ρ(q) = 2, |T₀| = 2**.

`search_beta.py` looked at 172 uncovered G1F_nochain states with n = 5–7 (and 1,133 more inside `checks.py`, 10 of
them with β = 1). None had |T₀| ≥ 2, so this is a hole in the argument, not a known failure.

Lemma P and Corollary P as stated are correct (§8 below).

## 4. §20 count lemma: correct; "(s1′) always holds" and the Corollary are misstated (gap, precision)

*The lemma* (l. 1246–1287) is correct. I checked each step:
- Step 1: E′ is 3-good, since q ∈ U′. A threat needs two goods below the P′-pick, so the pick is a_x.
- Step 3: a (β) agent cannot be a chain agent. Its P-pick would be b_x or c_x, which are junk. If t had no pick, all of
  R_t was taken. So (β) agents keep their bases, and (I3) makes them block leaders. Lemma E is not needed, as the
  text says.
- Step 4: the slots are distinct. The block-0 slot for Y_t is t or another terminal of block 0. τ(x) lies in x's
  block, which is not block 0. r is off the chain because chain interiors are frozen.

On random states the lemma's hypotheses held for 35,118 (chain, O) pairs, and (b) held in all of them. Separately,
in 12,617 cases the w-construction was needed (block 0 had no terminal besides t and r), and it always produced a
chain to t satisfying (s1′).

*Misstatement* (l. 1289): "**(s1′) and (s3) always hold**". The proof of (s1′) (l. 1294–1305) shows something
weaker: for every terminal t reachable from q, *some* need chain q → … → w → t satisfies (s1′). That chain is built
by taking w the last-processed agent with a chain from q whose pick t needs. A given chain to t can fail (s1′): its
second-to-last pick may also be needed by a frozen agent u, when block 0 has no terminal besides t and r. The
lemma's hypotheses refer to a given chain.

The **Corollary** (l. 1307) inherits this: "for some need chain from q to a terminal t … rotating q to t" must mean
rotating along the (s1′) chain to the same t. This is legitimate because (s2) does not depend on the chain for a
fixed t. By step 3, class (β) is the set of 3-good x ∉ U with Y_x = a_x, {b_x, c_x} ⊆ J and W_t ⊄ R_x, none of which
involves the chain. But the text should say so.

*Smaller points:*
- If B_t = ∅, "Y_t" (l. 1258, step 2, step 4) does not exist. Then class (α) is empty and Y_t's slot is not needed.
  The proof goes through with that reading, which should be stated.
- l. 1302: "processed after u" should be "processed at or after u". The last agent before t may be u itself; it is
  still processed after w.
- (s3) is vacuous with q first, as the text proves. The proof is correct.

## 5. §24 fall-accounting lemma: gap (minor)

Theorem Φ (l. 1469–1500) is correct: see §11.

The **fall-accounting lemma** (l. 1505–1545) is correct when r has a pick. I checked items 1–3 line by line:
- Y_k ≻_k g;
- NA′ ⊆ NA ∪ {h};
- (V1), (V2), with h ∉ W_r;
- k is free and r is frozen;
- the identity S′ − cap′(k) = S − cap(r) + |F_r| − ε. ε can only arise from Y_k ≻_k h ≻_k g, and an agent counted in
  ε cannot also be in F_r.

The random test checked the identity on 81,836 states with 0 failures. This includes 14,652 states where r has no
pick, under the reading given below.

Three precision issues:
- *Y_r = none.* The fall is stated "its pick Y_r (if it has one)" (l. 1497), but F_r is defined as the picks "r ranks
  strictly between Y_k and Y_r" (l. 1512). With no pick this must read "below Y_k". With that reading the identity
  holds (cap(r) = 2), and my test used it. Lemma F assumes Y_r exists, so this affects only the general Theorem Φ
  discussion.
- *Item 4* (l. 1515–1518), "r is less exposed in P′", compares r's exposure as owner in P, which is undefined, with its
  exposure in P′. It is not a statement that can be checked. The precise analogue of Lemma R(c) would be: every agent
  other than r and k that is threatened by W_r with its P′-base is in E_r.
- l. 1541: "No other need changes" holds because only r's and k's bases change. It is worth saying explicitly that
  k's old needs (the goods above Y_k) stay needed, since N_k ⊆ N′_k.

## 6. §29 Lemma D: correct

*Statement* (l. 1851): demˢ(r) − (S − cap(r)) ≤ max(0, ρ(q) − |T₀|) + β. I checked every bullet of the slot
assignment:
- (F′, D) is admissible in A₄ˢ(r);
- τ(x) ≠ r for x ∉ B\*, and τ(x) ∉ F′;
- t′ ∈ B\* is not exposed;
- the T₀ slots lie in block 0;
- the assigned slots are distinct across blocks.

Lemma E is used with W = J ∪ B_r, which is its setting. The random test checked the inequality on 200,133 states:
0 violations. The proof also gives the sharper bound max(0, ρ(q) + β − |T₀|) (§3).

*Minor:* l. 1865 says "q ∈ F holds no slot", but the lemma does not assume q frozen. If q ∈ T (case (Tb)), then q ∈ T₀,
and its own slot is one of the T₀ slots given to D_q. The bound still holds. "LB⁺'s bad case" in (U2) means the bad
case without its disjointness clause, as the definition of β says.

## 7. §17 q-first structure lemma: correct

- (a): ℓ_q = q ∈ T in A₄ᵀ.
- (b): r = q forces U = N ∖ {q}, so NA = ∅ and F = ∅.
- (c): the chain to r puts q ∈ B\*, so there is one block, k\* = q, and E_r ∖ {q} = ∅ by Lemma E(i). r ∈ T while q ∈ F,
  so r is 3-good.

The reduction to "(Tb) or G1F_nochain" uses only the case structure of A₄, B₄, B₄ʷ and A₄ᵀ with one 4-good agent,
which I re-derived. (c) was confirmed by an exact owner search after the rotation on 5,806 random states, and (b) on
629. `c4check`'s class 6 ("other", which would be a theorem violation) never occurs; see the checker section.

## 8. §30 Lemma P and Corollary P: correct as stated

- Lemma P (l. 1906): |J′| = |J| − 2 + |B_t|. Caps do not drop off the chain because NA′ ⊆ NA, which uses v_q(O) > a_q.
  t goes from 2 − |B_t| to 1. Hence ω′ ≤ ω − 1.
- Corollary P (l. 1921): since |T₀| = 1, the "otherwise" branch of the (s1′) proof applies. It gives a chain whose end
  stays a terminal; Lemma P then gives ω′ ≤ 0, and the fallback applies.

Random test: 40,647 Lemma P instances and 333 Corollary P instances, 0 failures. The gap is only in *when* the hypothesis
|T₀| = 1 holds (§3).

## 9. §28 Theorem A₄ˢ(o): correct

Lemma 2₄ is per agent and survives later placements; for an upgraded owner, `k4/c4one.md` §5 shows it still applies
when |B_o ∩ R_x| ≤ 1, and I re-checked the four cases of its proof with |B_o| = 2. The D goods fit into the remaining
slots, and X_o ⊆ W_o ∖ D. demˢ ≤ Σ dem holds, as claimed: take F′ = E_o^f and D = ∪ D_x. Random test: 594,785
certified non-r owners, plus owner r wherever A₄ˢ(r) certifies; every completion of the proof is EFX₀.

## 10. §31 Theorem S⁺: correct

The modified assignment is sound:
- D_q = ∅ frees a T₀ slot. It goes to x's good when x = k\* is in the bad case, or to k\*'s good when β = 1 and
  x ≠ k\*;
- q is protected through (i) and (iii);
- x keeps one good of {b_x, c_x} out.

Small slip (l. 1985): "R_x ∩ (W ∖ D) ⊆ π_x ∖ {g}" should be "⊆ {b_x, c_x} ∖ {g}", because one of b_x, c_x may be Y_r.
It is still at most one good. Random test: 44,634 instances, 0 failures.

## 11. §24 Theorem Φ: correct

It is Theorem 1′₄ restated for the rotated state:
- the owner is free in P′;
- |O| ≤ 2, since k ≠ q is 3-good and Y_k ∉ W_t;
- (c′) gives (OC₄) for everyone except the upgraded agents of P, whose bases are envy-free.

The extension to O = ∅ (§25) is correct: k needs R_k, and R_k ∩ J′ = ∅.

## 12. §27 Lemma F: correct

- r ≠ q;
- R_r ∩ J holds at most the good below Y_r;
- X_k = J;
- (F-b) covers every agent whose base is unchanged;
- (F-c) gives the accounting lemma's hypotheses.

Random test: 26,560 instances, every completion EFX₀. Corollary S: 10,810 instances, every completion EFX₀.

## 13. §21 two-junk fallback: correct

A good g of the two-good O can threaten y only if y needs g, and J′ ∩ NA′ = ∅. The argument does not even need
O ⊆ J: any two-good O ⊆ W_t works. Random test: 37,803 instances, 0 failures.

## 14. §19 Theorem B₄ʷ-end: correct

The theorem is Theorem 1′₄ with (b′) as (OC₄):
- O ∩ NA′ = ∅;
- q is free with needs ∅ by (a), so q is a valid owner for Theorem 1′₄;
- |O| ≥ 2 follows from (a).

Precision: "S′ (the slots of P′)" (l. 1173) should be Σ_{i ≠ q} max(cap′(i), 0). With |O| = 3, cap′(q) = −1 must not
be subtracted. The checker uses the correct sum.

---

## Checker audit

### A. Where the runs come from: `one4_qfirst.runs()` and `c4check.c` (most important)

`runs()` calls `c4check -X -Y -P2 -u2 -i20 -Z3 -K<cls> -KL100000 -Q` for classes 1–5 and keeps the KCASE lines.
- *Meaning of "uncovered".* KCASE is printed (`c4check.c` l. 464) when `construct1()` is false. With `-P2` that means
  none of A₄, B₄, B₄ʷ, A₄ᵀ, A₄⁺(r), A₄⁺(o) certifies the run. This is §17's notion. ω ≤ 0 runs count as covered.
  -Q forces the first insertion to be q.
- *Classes.* Class 2 is "q exposed, frozen, no need chain from q to r through frozen agents" (`first_chain`), which is
  G1F_nochain; class 5 is (Tb). Class 6 ("other") is not requested by `runs()`. It is reachable only through a
  theorem violation, and the profile-weighted `C4Y` counters show it never occurs at n = 3, 4, with no VIOL counter
  set.
- *-KL.* `kshown` is incremented only on KNEW lines. With -Z3 and -Q no change is ever tried, because
  `maxchoice[0] = 1`. So the cap is never reached.
- **The runs are leaf representatives.** `c4check` enumerates profiles lazily: q's 12 types per ranking stay one set
  until a comparison separates them. `report()` prints the *first* type of each agent's set (l. 954). A KCASE line is
  one profile standing for a leaf (and for intermediate leaves re-run after a split); the dedupe in `runs()` is by
  that printed line. The other profiles of the leaf agree with it on every comparison `c4check` made. But the
  downstream scripts make comparisons `c4check` did not make, such as v_q(O) vs a_q and the threat tests of (b′).
  So their verdicts are established for the representative only.

I re-ran the same call with `-b` (every profile its own leaf; I confirmed it yields the same weighted `C4Y` counts as
the lazy run, 260 and 14,812 + 10,044 + 538,812, so the enumeration is faithful). Results:

| n | KCASE lines (lazy, as reported) | uncovered (profile, q-first run) pairs (`-b`) | B₄ʷ-end (b′) holds on the `-b` pairs |
|---|---|---|---|
| 3 | 120 | 212 | 212 |
| 4 | 4,368 | 8,136 | 8,136 |
| 5 | 116,526 | 248,476 | 246,268 |

At n = 5 the remaining 2,208 pairs are covered as follows:
- 1,792 by Corollary S (class F2);
- 416 by Lemma F (class F1);
- all 2,208 also by a fall with owner k (Theorem Φ).

No pair is covered by none of B₄ʷ-end, Corollary S and Lemma F, and every pair is in class G1F_nochain (no (Tb)).
This run took 23 minutes with 2 workers (`brute_n5.py`), using the repository's own checkers on each pair. So §27's
table and the C₄¹-Q∀ evidence survive on all pairs, but with different counts. The class proportions also shift:
- F1 + F2 make up 2,208 / 248,476 of the pairs;
- they make up 796 / 116,526 of the representatives.

The per-profile counts of §22 are affected the same way. At n = 3, 4 the profiles with no q-first run covered by the
theorems number 212 and 6,840. That is `c4check`'s own profile-weighted `fails` total, confirmed with `-b`. §22 reports
120 and 3,660 distinct representatives.

So every count of "uncovered q-first runs" in §17–§31 is a count of distinct representatives. The same holds for every
"profiles" count in §22–§24: `one4_qfirst_profiles.py` and `one4_other_rot.py` take the set of `vals=` strings of
FAIL lines of a separate `-i2` call, and those are leaf representatives too. There is also a matching issue:
- `one4_other_rot.job` (l. 104–111) silently drops a FAIL representative that has no KCASE line with exactly the same
  `vals=` string (the two calls split differently);
- `one4_qfirst_profiles.py` counts such a representative as "covered by neither", which is conservative.

Both scripts report 104, so nothing was dropped here, but the code does not guarantee it.

The claims "at n ≤ 4 every uncovered q-first run is covered by proved statements" (§19, §21) and "a written proof of
C₄¹∃ at n ≤ 4, case by case" are true on the full `-b` set. But the repository's logs do not establish them, since
they cover about half the pairs. *Recommendation:* run the pipeline with `-b` (or print every type of a leaf), and
state the counts as (profile, run) pairs.

### B. `k4/one4_b4w_end.py` (§19), including `threatened()`

Faithful to §19.
- `threatened()` is the definition of `k4/c4.md` §1: the max over all h in the bundle, including goods x does not
  value. This is the corrected version described in §19.
- Chains go through frozen agents to the first terminal. O ranges over all subsets of R_q ∩ W_t with |O| ≥ 2 and
  v_q(O) > a_q, so O may contain Y_t and may have 3 goods, as the theorem allows.
- The threat test is over x ∉ U′, x ≠ q, with P′-bases.
- Taking |C′| = min(|J′|, S′) only is justified by monotonicity.
- S′ excludes q, which is correct (see §14).
- Validity of P′ is not checked, but the theorem proves it from (a).

Nothing is vacuous: on n = 3, 4 every KCASE run has a chain and a valid O.

### C. `k4/one4_rot_owner.py` (§24, Theorem Φ)

Faithful:
- k ≠ q frozen;
- every chain and every nonempty O ⊆ R_k ∩ W_t;
- needs as the theorem defines them;
- (V1), (V2);
- o free in P′;
- (c′) over j ≠ o not upgraded in P;
- C′ placed into slots and confirmed by `raw_efx0`.

*Definition mismatch (labels only):* `r = max((i for i in Tm if nd[i]), …)` (l. 34; same in `one4_other_rot.py`
l. 64) is the last *needy terminal*, not `k4/c4.md`'s r (the last non-upgraded agent). They differ whenever the
latter holds its top. The shape label "t = r" in §24's table and in "In every one, the shape s = 1, t = r, |O| = 1,
owner k works" uses the script's r. The hypothesis check itself does not depend on the label.

I re-checked the 104 profiles (`rlabel.py`): in all 104 runs the two r's coincide, and every profile has an owner-k
fall of length 1 ending at `k4/c4.md`'s r. So §24's claim stands; the code would mislabel it elsewhere. `one4_fall.py`,
`one4_fall_f1.py`, `one4_shared.py`, `one4_a4s.py`, `one4_deficit.py` and `one4_shared_plus.py` use the correct r.

### D. `k4/one4_fall.py` (§25)

Faithful:
- the fall with O = R_k ∩ W_t, including O = ∅ with needs R_k;
- validity;
- every free owner;
- (c′);
- `raw_efx0` (it raises on a failure).

r is `k4/c4.md`'s. The "with t = r" count uses it.

### E. `k4/one4_fall_f1.py` (§27)

Faithful to (F-a)–(F-d):
- the h condition is coded as "skip if v_k(h) > v_k(g) and h lies in a two-good base";
- F_r and ε follow the definitions of §24, including "frozen in P" (implied) and "not needed by k in P′";
- the completion is checked by bundle equality with J and by `raw_efx0`.

It returns at the first k that works, so the tallies of "F-b fails" etc. are first-failure labels, not exclusive
classes.

### F. `k4/one4_shared.py` (§26)

Checks Corollary S's hypotheses exactly. "Exposed" excludes r, so the x = r issue of Lemma S cannot arise here. It
tests one slot choice for g (the first free agent other than r); Theorem 1′₄ makes any choice work. Its class "F2"
(B₄ʷ-end fails and some O ⊆ Q beats a_q) matches §25.

### G. `k4/one4_a4s.py` (§28)

Faithful:
- owners are restricted as in A₄⁺(o);
- E_o^f is free, with a pick and |R_x ∩ B_o| ≤ 1;
- demˢ is minimized over every F′ ⊆ E_o^f and every D ⊆ J (not only D ⊆ R_x);
- the completion is the proof's, built in its order (F′ first, with the best junk good not yet placed; then D; then
  any junk), and checked by `raw_efx0`.

### H. `k4/one4_deficit.py` (§29)

Faithful: T₀, k\* (first processed agent of r's block), β, ρ(q), and demˢ(r) from `one4_a4s`. β = 1 when k\* has no
chain at all (`ends <= {r}` with ends empty) cannot arise, since frozen agents have chains by (A4).

### I. `k4/one4_lemma_p.py` (§30): tests a wider, partly ill-defined set

l. 42 sets q's needs to ∅ for every two-good O ⊆ R_q ∩ J, including O with v_q(O) ≤ a_q. For those O, Lemma P's
hypothesis fails, and q's true needs (a_q, possibly more) would freeze agents; the script's P′ is then wrong. So the
reported pair counts (288, 9,816, 270,658) are not counts of Lemma P instances.

At n ≤ 4 every counted pair happens to satisfy v_q(O) > a_q (my re-count: 288 of 288, 9,816 of 9,816). At n = 5 the
ρ(q) = 1 runs can contain pairs outside the hypothesis. No false "0 violations" results: the in-scope pairs are
computed correctly. *Fix:* skip O with v_q(O) ≤ a_q. The "|T₀| = 1" tally is restricted to β = 0, which matches what
§30 proves (but see §3 above).

### J. `k4/one4_shared_plus.py` (§31)

`hyp()` (l. 36) loops over every x ≠ q, not upgraded, 3-good and threatened by W, *without excluding x = r*. Agent r
holding its top is "threatened" by its own W whenever W has a good r does not value. So the script's "S⁺ hypotheses"
set is a superset of Theorem S⁺'s, and its "F2 structure" test is likewise not Corollary S⁺'s exactly.

No false negative results: the conclusion was checked on the larger set. But the script cannot detect the x = r gap of
§1, because it applies the same widened test to both sides. Its "class F2" is defined as "Corollary S holds and
B₄ʷ-end fails", which agrees with §25's class on the data (588 = 588) but is a different definition.

### K. `k4/one4_b4w_end_s123.py` (cited in §20)

Its class (β) is built from E_r (exposure with respect to W = J ∪ B_r), plus r when r is threatened by W_t. The lemma
builds (β) from E′ (exposure with respect to W_t in P′). Its (s1) is only the first disjunct of (s1′). The two
definitions of (β) agree except in edge cases (for example, r without a pick and J = {b_x, c_x}). So §20's reported
(s2) counts measure a nearby condition. It is evidence only, and nothing is claimed from it.

### Summary of the checker audit

No "0 violations" claim of §17–§31 is vacuous: every hypothesis set is nonempty on the data. Three scripts test a
condition slightly different from the text (§I, §J, §C's label). The main limitation is the representative sampling
of §A, which affects every count and every "every run / every profile" claim.

## Independent test (`harness.py`, `checks.py`, `search_beta.py`, `cover.py`)

**Setup.**
- Instances: random instances with one 4-good agent q and 3-good agents, n = 3–6 (5–7 in `search_beta.py`), every
  good valued by someone. Values are generic reals with strict balance (a < b + c, and a_q < b_q + c_q + d_q).
- Runs: q is inserted first, the other insertions are random, and P-steps follow LB's key or a random order. Then
  envy-free upgrades to the fixpoint.
- The definitions are re-implemented from the text, not imported from the repository's scripts.
- Each lemma's hypotheses are evaluated as stated, then its conclusion. Where a completion is claimed, it is built as
  the proof builds it and tested against the raw EFX₀ definition.

**Totals.** 630,419 instances, of which 200,133 have ω ≥ 1. The only failures are those reported above: Lemma S's x
part with x = r, and the proof of Corollary S⁺ with x = r. Corollary S⁺'s conclusion held in all 67 states that
satisfy its hypotheses.

| statement | hypothesis instances | failures |
|---|---|---|
| §17 (b) and (c) (exact owner search after the rotation) | 629 / 5,806 | 0 |
| §19 B₄ʷ-end: P′ valid | every rotation tried | 0 |
| §20 count lemma ⇒ (b) | 35,118 (chain, O) pairs | 0 |
| §20 the w-construction gives (s1′) | 12,617 | 0 |
| §21 fallback | 37,803 | 0 |
| §24 fall accounting (validity, k free, r frozen, identity) | 81,836 (14,652 with r without a pick) | 0 |
| §26 Corollary S | 10,810 | 0 |
| §27 Lemma F | 26,560 | 0 |
| §28 A₄ˢ(o) completion | 594,785 owners ≠ r, plus owner r | 0 |
| §29 Lemma D, and the same bound for A₄⁺(r) | 200,133 | 0 |
| sharpened Lemma D, max(0, ρ(q) + β − \|T₀\|) | 106,869 | 0 |
| §30 Lemma P | 40,647 | 0 |
| §30 Corollary P | 333 | 0 |
| §31 Theorem S⁺ | 44,634 | 0 |

**Uncovered states.** I call a state uncovered when q is frozen and exposed, has no need chain to r, and no owner
passes A₄⁺(o). `checks.py` found 1,133 such states and `search_beta.py` 172 more:
- every one had |T₀| = 1, including 10 with β = 1;
- q free and exposed with no A₄⁺(o) owner, the would-be uncovered (Tb), never occurred, so (Q-Tb) also held there.

`cover.py` looked at 2,597 further uncovered states. All were covered by B₄ʷ-end (b′). This is evidence for the open
C₄¹-Q∀ beyond the certified cores; it proves nothing.

## What I would ask the authors to change

1. Corollary S⁺: handle x = r, either by the repair of §1 or by assuming x ≠ r. Lemma S: add x ≠ r.
2. §29–§30: replace "Lemma D makes owner r valid" by the A₄⁺(r) form of Lemma D's bound (§3). Sharpen Lemma D to
   max(0, ρ(q) + β − |T₀|), which its proof already gives. Mark the one remaining case, "β = 1, ρ(q) = 2, |T₀| = 2",
   as open in the case split, or prove it impossible.
3. §20: state (s1′) as "for each terminal t reachable from q, some chain to t satisfies (s1′)". Note that (s2) does
   not depend on the chain for a fixed t, and that the Corollary rotates along that chain. Cover B_t = ∅.
4. §24: define F_r when r has no pick, and restate item 4 precisely or drop it.
5. Checkers: run with `-b` and report (profile, run) pairs. Restrict `one4_lemma_p.py` to v_q(O) > a_q. Exclude x = r in
   `one4_shared_plus.py`. Use `k4/c4.md`'s r in `one4_other_rot.py` and `one4_rot_owner.py`, or rename theirs.
