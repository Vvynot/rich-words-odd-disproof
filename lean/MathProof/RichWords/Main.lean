module

public import MathProof.RichWords.ExactBound
public import MathProof.RichWords.Richness
public import MathProof.RichWords.ExponentUpper
import Mathlib.Tactic

@[expose] public section

/-!
# Lower-Bound Attainment, Alphabet Surjectivity, and Main Proof Assembly

Proves exact critical-exponent attainment at index `i = 1` (`w_odd_attainsExp`),
full alphabet coverage (`w_odd_surj`), and assembles `rich_words_odd_disproof_proof`
for `Solution.lean`.
-/

namespace RichWordsOddDisproof

/-- At exact index `i = 1`, `w_odd r` contains the factor `0 R_r 0 R_r 0`
    of length `2 * |R r| + 3`. -/
lemma factor_w_odd_one_eq {r : ℕ} (hr : 2 ≤ r) :
    factor (w_odd r) 1 (2 * (R r).length + 3) = [0] ++ R r ++ [0] ++ R r ++ [0] := by
  have hM : [0, 0] ++ M r (2 * r + 1) =
      [0] ++ ([0] ++ R r ++ [0] ++ R r ++ [0]) ++ ([0] ++ Ptop r) := by
    rw [M_eq_k]
    simp [Ptop2, Ptop, List.append_assoc]
  have hlen : 1 + (2 * (R r).length + 3) ≤ ([0, 0] ++ M r (2 * r + 1)).length := by
    rw [hM]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [factor_w_odd_eq_slice hr hlen, hM]
  have hdrop : ([0] ++ ([0] ++ R r ++ [0] ++ R r ++ [0]) ++ ([0] ++ Ptop r)).drop 1 =
      ([0] ++ R r ++ [0] ++ R r ++ [0]) ++ ([0] ++ Ptop r) := by
    simp
  rw [hdrop, List.take_left']
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The factor `[0] ++ R r ++ [0] ++ R r ++ [0]` has period `(R r).length + 1`. -/
lemma hasPeriod_zero_R_zero_R_zero (r : ℕ) :
    HasPeriod ([0] ++ R r ++ [0] ++ R r ++ [0]) ((R r).length + 1) := by
  set v : List ℕ := [0] ++ R r
  have hv_len : v.length = (R r).length + 1 := by
    simp only [v, List.length_append, List.length_cons, List.length_nil]
    omega
  have hu_eq : [0] ++ R r ++ [0] ++ R r ++ [0] = v ++ (v ++ [0]) := by
    simp [v, List.append_assoc]
  rw [hu_eq]
  refine ⟨Nat.succ_pos _, ?_⟩
  intro i hi
  have hi' : i < v.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    omega
  by_cases hlt : i < v.length
  · rw [List.getElem_append_left hlt]
    rw [List.getElem_append_right (by omega : v.length ≤ i + ((R r).length + 1))]
    rw [List.getElem_append_left (by omega : i + ((R r).length + 1) - v.length < v.length)]
    congr 1
    omega
  · have hi_eq : i = v.length := by omega
    subst hi_eq
    rw [List.getElem_append_right (le_refl _)]
    rw [List.getElem_append_left (by omega : v.length - v.length < v.length)]
    rw [List.getElem_append_right (by omega : v.length ≤ v.length + ((R r).length + 1))]
    rw [List.getElem_append_right (by omega : v.length ≤ v.length + ((R r).length + 1) - v.length)]
    simp [v]

/-- The factor of `w_odd r` at index `1` of length `2 * |R r| + 3` has period `|R r| + 1`. -/
lemma factor_w_odd_one_hasPeriod {r : ℕ} (hr : 2 ≤ r) :
    HasPeriod (factor (w_odd r) 1 (2 * (R r).length + 3)) ((R r).length + 1) := by
  rw [factor_w_odd_one_eq hr]
  exact hasPeriod_zero_R_zero_R_zero r

/-- **Exact Lower Bound Attainment for `w_odd r`:**
    For every `r ≥ 2`, the factor `0 R_r 0 R_r 0` occurs at index `i = 1` in `w_odd r`
    with length `m = 2 * |R r| + 3` and period `t = |R r| + 1`. Together with
    `w_odd_avoidsExpGt`, this proves that the critical exponent of `w_odd r` is
    EXACTLY `(2 * |R r| + 3) / (|R r| + 1) = 2 + 6 / (7 * 4^r - 10)`. -/
theorem w_odd_attainsExp {r : ℕ} (hr : 2 ≤ r) :
    ∃ i m t, HasPeriod (factor (w_odd r) i m) t ∧
      m = 2 * (R r).length + 3 ∧ t = (R r).length + 1 :=
  ⟨1, 2 * (R r).length + 3, (R r).length + 1, factor_w_odd_one_hasPeriod hr, rfl, rfl⟩

lemma B_mem_of_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) :
    c ∈ B r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [B_two]
    have hc : c = 1 ∨ c = 2 := by omega
    rcases hc with rfl | rfl <;> simp
  | succ m hm ih =>
    rw [B_succ hm, A_succ]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hcm : c ≤ m
    · exact Or.inl (Or.inl (Or.inl (Or.inl (ih hcm))))
    · have : c = m + 1 := by omega
      subst this
      exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))

lemma R_mem_of_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) :
    c ∈ R r := by
  rw [R_def]
  exact List.mem_append_left _ (B_mem_of_bounds hr h1 h2)

/-- Every letter in `{0, 1, ..., 2r}` actually occurs in `w_odd r` (surjectivity onto the
    `(2r + 1)`-letter alphabet). -/
theorem w_odd_surj {r : ℕ} (hr : 2 ≤ r) :
    ∀ c, c < 2 * r + 1 → ∃ i, w_odd r i = c := by
  intro c hc
  suffices hmem : c ∈ [0, 0] ++ M r (4 * r + 2) by
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    exact ⟨i, w_odd_eq_getElem hr hi⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hcr : c ≤ r
    · have hR : c ∈ R r := R_mem_of_bounds hr (by omega) hcr
      have hPtop2 : c ∈ M r (2 * r + 1) := by
        rw [M_eq_k]
        simp [Ptop2, Ptop, hR]
      rcases M_prefix_le hr (show 2 * r + 1 ≤ 4 * r + 2 by omega) with ⟨t, ht⟩
      rw [List.mem_append, ← ht]
      exact Or.inr (List.mem_append_left _ hPtop2)
    · have hc' : c - r ∈ R r := R_mem_of_bounds hr (by omega) (by omega)
      have htau : tau r (c - r) = c := by
        unfold tau
        split_ifs <;> omega
      have hPtop : c - r ∈ M r (2 * r) := by
        rw [M_lt_k (by omega), Pext_top]
        simp [Ptop, hc']
      have hstep : M r (4 * r + 2) =
          M r (4 * r + 1) ++ [0, 0] ++ (M r (2 * r)).map (tau r) ++ [0, 0] ++ M r (4 * r + 1) := by
        have h := M_succ_ge_k (r := r) (n := 4 * r + 1) (by omega)
        simpa [show 4 * r + 1 - (2 * r + 1) = 2 * r by omega] using h
      have hmap : c ∈ (M r (2 * r)).map (tau r) := List.mem_map.mpr ⟨c - r, hPtop, htau⟩
      rw [List.mem_append, hstep]
      exact Or.inr (by simp [hmap])

/-- **MAIN THEOREM (`rich_words_odd_disproof`):**
    Infinite disproof of Dvořáková–Mol–Pelantová's Conjecture 1.1 (`arXiv:2611.13676`)
    for EVERY odd alphabet size `d = 2 * r + 1 ≥ 5` (`r ≥ 2`).

    For every `r ≥ 2`, there exists a unique real root `λ > 2` of
    `x^(2r+1) - 2 x^(2r) - 1 = 0`, and the explicit infinite word `w_odd r : ℕ → ℕ`:
    1. takes values strictly in `{0, 1, ..., 2r}` and uses every letter of this
       `(2r + 1)`-letter alphabet (`w_odd_lt`, `w_odd_surj`),
    2. is rich (`IsInfRich (w_odd r)`),
    3. has critical exponent EXACTLY `(2 * |R r| + 3) / (|R r| + 1)` — avoiding every
       strictly larger fractional exponent (`AvoidsExpGt`) and attaining this exact
       ratio at index `i = 1` (`w_odd_attainsExp`), and
    4. satisfies
       `(2 * |R r| + 3 : ℝ) / (|R r| + 1 : ℝ) = 2 + 6 / (7 * 4^r - 10) < 1 + 1 / (3 - λ)`. -/
theorem rich_words_odd_disproof_proof (r : ℕ) (hr : 2 ≤ r) :
    ∃ (w : ℕ → ℕ) (p q : ℕ),
      0 < q ∧
      (∀ i, w i < 2 * r + 1) ∧
      (∀ c, c < 2 * r + 1 → ∃ i, w i = c) ∧
      IsInfRich w ∧
      AvoidsExpGt w p q ∧
      (∃ i m t, HasPeriod (factor w i m) t ∧ m = p ∧ t = q) ∧
      (∃! lam : ℝ, 2 < lam ∧ charPoly r lam = 0) ∧
      ∀ lam : ℝ, 2 < lam → charPoly r lam = 0 →
        (p : ℝ) / (q : ℝ) = (2 : ℝ) + 6 / (7 * (4 : ℝ) ^ r - 10) ∧
        (p : ℝ) / (q : ℝ) < 1 + 1 / (3 - lam) := by
  refine ⟨w_odd r, 2 * (R r).length + 3, (R r).length + 1, Nat.succ_pos _,
    w_odd_lt hr, w_odd_surj hr, w_odd_isInfRich hr, w_odd_avoidsExpGt hr,
    w_odd_attainsExp hr, existsUnique_lambda r (by omega), ?_⟩
  intro lam hlam_gt hlam_root
  have hR_nat : 6 * (R r).length = 7 * 4 ^ r - 16 := R_length_formula hr
  have h4r_nat : 16 ≤ 4 ^ r := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hR_real : (6 : ℝ) * ((R r).length : ℝ) = 7 * (4 : ℝ) ^ r - 16 := by
    have h1 : 6 * (R r).length + 16 = 7 * 4 ^ r := by omega
    have h2 : ((6 * (R r).length + 16 : ℕ) : ℝ) = ((7 * 4 ^ r : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hden1 : ((R r).length : ℝ) + 1 ≠ 0 := by positivity
  have hden2 : 7 * (4 : ℝ) ^ r - 10 ≠ 0 := by
    have h4r : (16 : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast h4r_nat
    linarith
  have heq_ratio : ((2 * (R r).length + 3 : ℕ) : ℝ) / (((R r).length + 1 : ℕ) : ℝ) =
      (2 : ℝ) + 6 / (7 * (4 : ℝ) ^ r - 10) := by
    push_cast
    rw [div_eq_iff hden1]
    field_simp [hden2]
    linarith
  exact ⟨heq_ratio, heq_ratio ▸ lemma5_strict_disproof r hr hlam_gt hlam_root⟩

end RichWordsOddDisproof
