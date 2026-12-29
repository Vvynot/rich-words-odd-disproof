# Independent Verification Record

## Clean-Room Lean 4 Verification (v2.0.0)
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Isolated clean-room build:** Rebuilt `MathProof.RichWordsOddDisproof` from scratch with zero precompiled `MathProof/*.olean` files (178s, `Build completed successfully (6670 jobs)`). Full log archived in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** `CLEAN: 0 matches` for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`.
- **Definition fidelity:** `IsPal`, `palFactors`, `IsRich`, `IsInfRich`, `HasPeriod`, `AvoidsExpGt`, and `charPoly r x = x^(2r+1) - 2 x^(2r) - 1` audited verbatim against `arXiv:2611.13676` Conjecture 1.1 and `arXiv:2509.06104` Property 7.

### `#print axioms` Results
- `RichWordsOddDisproof.rich_words_odd_disproof`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_attainsExp`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_surj`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_isInfRich`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_avoidsExpGt`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.lemma5_strict_disproof`: `[propext, Classical.choice, Quot.sound]`

## Independent Python & C++ Cross-Checks
- `scripts/verify.py` (log in [`verification/verify_py.log`](verification/verify_py.log)): passes all 6 suites in ~9.3s, including exact `pi_d(sigma_k^t(A))00 == F[k+t]` for `t >= 0`, exact `i = 1` factor `0 R_r 0 R_r 0`, richness & critical exponent checks up to 2.46M letters ($d=9$), and explicit regression verification of `v1.0.0`'s buggy `A -> 00 B_r` draft coding.
- `scripts/verify_infinite_odd_disproof.cpp`: compiles with 0 warnings under `g++ -std=c++17 -Wall -Wextra -O2` and independently verifies $d = 5, 7, 9, 11$ (up to 19.6M letters for $d = 11$).
