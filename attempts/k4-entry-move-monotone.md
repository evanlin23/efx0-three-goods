# Monotone entry move: refuted at n = 5 (2026-11-29)

**Claim tried** (`k4/one4.md` §16). In every uncovered run (one 4-good agent q), inserting the last-processed entry at
its block's start never raises ω. Alternatively, some entry has that property. Together with a tie-breaking potential,
this would give C₄¹∃ by iterating the move, without Lemma X.

**Result.** Both claims hold at n ≤ 4 and fail at n = 5.

`k4/one4_entry_mono.py`, logs `results/k4_one4_entry_mono_n{3,4,5}.log`:

| n | uncovered runs | last entry: ω falls | unchanged | rises | every entry raises ω |
|---|---|---|---|---|---|
| 3 | 2,134 | 2,090 | 44 | 0 | 0 |
| 4 | 29,901 | 29,297 | 604 | 0 | 0 |
| 5 | 732,666 | 725,265 | 7,268 | **133** | **62** |

**Smallest failing configuration** (`attempts/k4_entry_move_monotone_fail.py`). n = 5, m = 8, class "q frozen, no chain to r":
- sets [[0,1,2,6],[2,4,5],[3,4,7],[3,6,7],[5,6,7]], vals [[3,5,6,7],[3,2,4],[3,2,4],[3,4,2],[3,2,4]];
- q = agent 0, one block, order (0, 4, 3, 2, 1);
- picks (6, 5, 4, 3, 7), junk {0, 1, 2}, agents 0, 3 and 4 frozen, ω = 1.

The only entry is agent 2, which holds 4 and needs 7. Inserting it first gives picks (2, 4, 7, 6, 5) and ω = 2: the
move hands neediness to more agents than it frees.

**Consequence.** The entry move still lowers the key in 732,376 of 732,666 n = 5 runs (§15). But neither "never worse"
form holds, so the iterated route of §16 needs a different move or potential. Lemma X itself is not affected: it still
holds on the data, through other single changes of an insertion step (§6).

    python3 k4/one4_entry_mono.py results/k4_certs_5_n4_1.json.gz
    python3 attempts/k4_entry_move_monotone_fail.py
