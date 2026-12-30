module

public import MathProof.RichWords.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 5: Unique Real Root & Strict Disproof Inequality

Proves existence and uniqueness of the real root `λ > 2` of
`charPoly r x = x^(2r+1) - 2 x^(2r) - 1 = 0` (`existsUnique_lambda`), and the
strict algebraic disproof `2 + 6 / (7 * 4^r - 10) < 1 + 1 / (3 - λ)` for all `r ≥ 2`
(`lemma5_strict_disproof`).
-/

namespace RichWordsOddDisproof

lemma charPoly_eq (r : ℕ) (x : ℝ) :
    charPoly r x = x ^ (2 * r) * (x - 2) - 1 := by
  unfold charPoly
  rw [pow_succ]
  ring

lemma charPoly_strictMonoOn (r : ℕ) : StrictMonoOn (charPoly r) (Set.Ici 2) := by
  intro x hx y hy hxy
  rw [charPoly_eq, charPoly_eq]
  have hx0 : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
  have hpow : x ^ (2 * r) ≤ y ^ (2 * r) := pow_le_pow_left₀ hx0.le hxy.le (2 * r)
  have hpow_pos : (0 : ℝ) < y ^ (2 * r) := pow_pos (by linarith) (2 * r)
  have hx2 : (0 : ℝ) ≤ x - 2 := by linarith [Set.mem_Ici.mp hx]
  have hlt : x ^ (2 * r) * (x - 2) < y ^ (2 * r) * (y - 2) := by
    calc x ^ (2 * r) * (x - 2)
        ≤ y ^ (2 * r) * (x - 2) := mul_le_mul_of_nonneg_right hpow hx2
      _ < y ^ (2 * r) * (y - 2) := mul_lt_mul_of_pos_left (by linarith) hpow_pos
  linarith

/-- For every `r ≥ 1`, `charPoly r` has a unique real root `λ > 2` (and in fact `2 < λ < 3`). -/
theorem existsUnique_lambda (r : ℕ) (hr : 1 ≤ r) :
    ∃! lam : ℝ, 2 < lam ∧ charPoly r lam = 0 := by
  have hcont : ContinuousOn (charPoly r) (Set.Icc 2 3) := by
    unfold charPoly
    fun_prop
  have hf2 : charPoly r 2 = -1 := by
    rw [charPoly_eq]; norm_num
  have hf3 : 0 < charPoly r 3 := by
    rw [charPoly_eq]
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (2 * r) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (charPoly r 2) (charPoly r 3) := by
    rw [hf2]; exact ⟨by norm_num, hf3.le⟩
  rcases intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont hmem with ⟨lam, hlam_icc, hlam_zero⟩
  have hlam_gt : 2 < lam := by
    rcases eq_or_lt_of_le hlam_icc.1 with rfl | hlt
    · rw [hf2] at hlam_zero; norm_num at hlam_zero
    · exact hlt
  refine ⟨lam, ⟨hlam_gt, hlam_zero⟩, ?_⟩
  rintro y ⟨hy_gt, hy_zero⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := charPoly_strictMonoOn r (Set.mem_Ici.mpr hy_gt.le) (Set.mem_Ici.mpr hlam_gt.le) hlt
    linarith
  · have := charPoly_strictMonoOn r (Set.mem_Ici.mpr hlam_gt.le) (Set.mem_Ici.mpr hy_gt.le) hgt
    linarith

lemma lambda_lt_three (r : ℕ) (hr : 1 ≤ r) {lam : ℝ}
    (hgt : 2 < lam) (hroot : charPoly r lam = 0) : lam < 3 := by
  by_contra hge
  push Not at hge
  have hf3 : 0 < charPoly r 3 := by
    rw [charPoly_eq]
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (2 * r) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hle : charPoly r 3 ≤ charPoly r lam := by
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_refl _
    · exact (charPoly_strictMonoOn r (by norm_num) (Set.mem_Ici.mpr hgt.le) hlt).le
  linarith

/-- Bernoulli reciprocal upper bound: if `0 ≤ t`, `n * t < 1`, then `(1 + t)^n ≤ 1 / (1 - n * t)`. -/
lemma pow_one_add_le_inv_one_sub {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) (hnt : (n : ℝ) * t < 1) :
    (1 + t) ^ n ≤ 1 / (1 - (n : ℝ) * t) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hden : 0 < 1 - (n : ℝ) * t := by linarith
  rw [le_div_iff₀ hden]
  have ht1 : t ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  have hbern : 1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
    have h := one_add_mul_le_pow (a := -t) (by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using h
  have hpow_nonneg : 0 ≤ (1 + t) ^ n := pow_nonneg (by linarith) n
  have hprod : (1 + t) ^ n * (1 - t) ^ n ≤ 1 := by
    rw [← mul_pow]
    have h1 : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
    rw [h1]
    have hle1 : 1 - t ^ 2 ≤ 1 := by nlinarith
    have hge0 : 0 ≤ 1 - t ^ 2 := by nlinarith
    exact pow_le_one₀ hge0 hle1
  calc (1 + t) ^ n * (1 - (n : ℝ) * t)
      ≤ (1 + t) ^ n * (1 - t) ^ n := mul_le_mul_of_nonneg_left hbern hpow_nonneg
    _ ≤ 1 := hprod

/-- Elementary growth bound: `6 * r * 24 ≤ 7 * 4^r - 4` for all `r ≥ 3`. -/
lemma linear_le_four_pow (r : ℕ) (hr : 3 ≤ r) :
    144 * r + 4 ≤ 7 * 4 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- **Lemma 5:** For every `r ≥ 2`, letting `λ > 2` be the unique positive real root of
    `x^(2r+1) - 2 x^(2r) - 1 = 0`, we have
    `2 + 6 / (7 * 4^r - 10) < 1 + 1 / (3 - λ)`. -/
theorem lemma5_strict_disproof (r : ℕ) (hr : 2 ≤ r) {lam : ℝ}
    (hlam_gt : 2 < lam) (hlam_root : charPoly r lam = 0) :
    (2 : ℝ) + 6 / (7 * (4 : ℝ) ^ r - 10) < 1 + 1 / (3 - lam) := by
  have h4r : (16 : ℝ) ≤ (4 : ℝ) ^ r := by
    have : (16 : ℕ) ≤ 4 ^ r := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    exact_mod_cast this
  have hden1 : 0 < 7 * (4 : ℝ) ^ r - 10 := by linarith
  have hden2 : 0 < 7 * (4 : ℝ) ^ r - 4 := by linarith
  have hlam_lt3 : lam < 3 := lambda_lt_three r (by omega) hlam_gt hlam_root
  have h3m : 0 < 3 - lam := by linarith
  set x₀ : ℝ := 2 + 6 / (7 * (4 : ℝ) ^ r - 4)
  have hx₀_gt2 : 2 < x₀ := by
    dsimp [x₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hden2]
  -- Step 1: Show charPoly r x₀ < 0
  have hfx₀ : charPoly r x₀ < 0 := by
    rw [charPoly_eq]
    have hx₀_sub : x₀ - 2 = 6 / (7 * (4 : ℝ) ^ r - 4) := by dsimp [x₀]; ring
    rw [hx₀_sub]
    suffices h : x₀ ^ (2 * r) * (6 / (7 * (4 : ℝ) ^ r - 4)) < 1 by linarith
    by_cases hr2 : r = 2
    · subst hr2
      dsimp [x₀]
      norm_num
    · have hr3 : 3 ≤ r := by omega
      have h4r3 : (64 : ℝ) ≤ (4 : ℝ) ^ r := by
        have : (64 : ℕ) ≤ 4 ^ r := by
          calc 64 = 4 ^ 3 := by norm_num
            _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr3
        exact_mod_cast this
      set t : ℝ := 3 / (7 * (4 : ℝ) ^ r - 4)
      have ht0 : 0 ≤ t := by positivity
      have hx₀_eq : x₀ = 2 * (1 + t) := by dsimp [x₀, t]; ring
      have h2r_pow : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
        rw [pow_mul]; norm_num
      have hlin : (144 * r + 4 : ℝ) ≤ 7 * (4 : ℝ) ^ r := by
        exact_mod_cast linear_le_four_pow r hr3
      have h2rt_le : (2 * r : ℝ) * t ≤ 1 / 24 := by
        dsimp [t]
        rw [mul_div_assoc', div_le_div_iff₀ hden2 (by norm_num : (0 : ℝ) < 24)]
        linarith
      have h2rt_lt1 : ((2 * r : ℕ) : ℝ) * t < 1 := by
        push_cast; linarith
      have hpow_le : (1 + t) ^ (2 * r) ≤ 24 / 23 := by
        have h1 := pow_one_add_le_inv_one_sub ht0 (2 * r) h2rt_lt1
        have h2 : 1 / (1 - ((2 * r : ℕ) : ℝ) * t) ≤ 24 / 23 := by
          push_cast
          rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 23)]
          linarith
        exact h1.trans h2
      have hfrac : (4 : ℝ) ^ r * (6 / (7 * (4 : ℝ) ^ r - 4)) < 23 / 24 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hden2 (by norm_num : (0 : ℝ) < 24)]
        linarith
      calc x₀ ^ (2 * r) * (6 / (7 * (4 : ℝ) ^ r - 4))
          = (4 : ℝ) ^ r * (1 + t) ^ (2 * r) * (6 / (7 * (4 : ℝ) ^ r - 4)) := by
            rw [hx₀_eq, mul_pow, h2r_pow]
        _ = (4 : ℝ) ^ r * (6 / (7 * (4 : ℝ) ^ r - 4)) * (1 + t) ^ (2 * r) := by ring
        _ ≤ (4 : ℝ) ^ r * (6 / (7 * (4 : ℝ) ^ r - 4)) * (24 / 23) := by
            apply mul_le_mul_of_nonneg_left hpow_le
            positivity
        _ < (23 / 24) * (24 / 23) := by
            apply mul_lt_mul_of_pos_right hfrac (by norm_num)
        _ = 1 := by norm_num
  -- Step 2: Deduce x₀ < lam from strict monotonicity of charPoly r
  have hx₀_lt_lam : x₀ < lam := by
    by_contra hle
    push Not at hle
    have hmono : charPoly r lam ≤ charPoly r x₀ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_refl _
      · exact (charPoly_strictMonoOn r (Set.mem_Ici.mpr hlam_gt.le) (Set.mem_Ici.mpr hx₀_gt2.le) hlt).le
    linarith
  -- Step 3: Algebraic equivalence x₀ < lam ↔ 2 + 6/(7*4^r - 10) < 1 + 1/(3 - lam)
  have hstep : 6 / (7 * (4 : ℝ) ^ r - 10) < (lam - 2) / (3 - lam) := by
    rw [div_lt_div_iff₀ hden1 h3m]
    have hx₀_lt' : 6 / (7 * (4 : ℝ) ^ r - 4) < lam - 2 := by dsimp [x₀] at hx₀_lt_lam; linarith
    have hmul : 6 < (lam - 2) * (7 * (4 : ℝ) ^ r - 4) := (div_lt_iff₀ hden2).mp hx₀_lt'
    nlinarith
  have heq : (1 : ℝ) + 1 / (3 - lam) = 2 + (lam - 2) / (3 - lam) := by
    field_simp
    ring
  linarith

end RichWordsOddDisproof
