# Independent Verification Record

## Modularized Palomar & Clean-Room Comparator Verification (`local/palomar-audit-2026-12-30`)
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`, `bwrap` sandboxed)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, matching `leanprover/lean4:v4.37.1`)
- **Source requirements (`check-lean-sources.py` + `lean --deps-json`):** All **13** `.lean` files in the repository use Lean 4's `module` header (`"isModule": true, "errors": []`) and have at most `3,026` physical lines (well below Palomar's `10,000`-line hard cap). `lean/Challenge.lean` is **89 lines** (`4,167` bytes, Palomar inline-display eligible) and imports only Lean `Init` and three Mathlib modules (`Mathlib.Data.Finset.Card`, `Mathlib.Data.List.Infix`, `Mathlib.Basic.Real.Basic`).
- **Clean-room build:** Rebuilt `MathProof`, `Challenge`, and `Solution` from scratch with zero precompiled `MathProof/*.olean` files (`170.30s`, `Build completed successfully (6697 jobs)`).
- **Clean-room `lake comparator` (`bwrap` sandboxed, `261.46s` wall time):**
  - `resolve_dependencies`: `success`
  - `build_challenge` / `export_challenge`: `success`
  - `build_solution` / `export_solution`: `success`
  - `compare_statements`: `success`
  - `check_axioms`: `success` (`[propext, Classical.choice, Quot.sound]` only)
  - `kernel_reports`:
    - `Lean default`: `success`
    - `nanoda` (`nanoda_bin`): `success`
    - `con-ron`: `success` (`con-ron: accepted 17121 declarations (--verified)`)
  - **Overall judgement:** `accepted`
- **Forbidden-token scan:** `CLEAN (0 matches)` for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` across all 12 proof/library `.lean` files (excluding `Challenge.lean`'s deliberate statement `sorry`).
- **Definition fidelity & external citation boundary:** `IsPal`, `factorsList`, `palFactors`, `IsRich`, `factor`, `IsInfRich`, `HasPeriod`, `AvoidsExpGt`, and `charPoly r x = x^(2r+1) - 2 x^(2r) - 1` are defined verbatim in `lean/Challenge.lean` and `lean/MathProof/RichWords/Spec.lean`. Lean proves exact $\mathrm{ce}(\mathbf{w}_{2r+1}) = 2 + 6/(7\cdot 4^r - 10) < 1 + 1/(3 - \lambda)$ for the unique real root $\lambda > 2$; identifying $1 + 1/(3 - \lambda) = E^*(\mathbf{u}_{4r+1})$ is an external mathematical citation to Dvořáková & Pelantová (*Electron. J. Combin.* 33(2) 2026 #P2.15, `doi:10.37236/14600`, `arXiv:2509.06104`, Property 7).

### `#print axioms` Results (`import Solution`)
- `RichWordsOddDisproof.rich_words_odd_disproof`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_attainsExp`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_surj`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_isInfRich`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.w_odd_avoidsExpGt`: `[propext, Classical.choice, Quot.sound]`
- `RichWordsOddDisproof.lemma5_strict_disproof`: `[propext, Classical.choice, Quot.sound]`

## Independent Python & C++ Cross-Checks
- `scripts/verify.py`: passes all 6 deterministic suites in `11.61s`, including exact `pi_d(sigma_k^t(A))00 == F[k+t]` for `t >= 0`, exact `i = 1` factor `0 R_r 0 R_r 0`, richness & critical exponent checks up to `2,464,505` letters ($d=9$), and explicit regression verification of `v1.0.0`'s buggy `A -> 00 B_r` draft coding (`27/13 > 35/17` at $d=5$, `83/41 > 147/73` at $d=7$, `307/153 > 595/297` at $d=9$).
- `scripts/verify_infinite_odd_disproof.cpp`: compiles with 0 warnings under `g++ -std=c++17 -Wall -Wextra -O2` and independently verifies $d = 5$ (`35/17`, len `170,165`), $d = 7$ (`147/73`, len `1,263,513`), $d = 9$ (`595/297`, len `1,231,062`), and $d = 11$ (`2387/1193`, len `19,613,910`).
