module

public import MathProof.RichWords.Main

@[expose] public section

/-!
# Proved Solution

Supplies the machine-checked proof of `RichWordsOddDisproof.rich_words_odd_disproof`
with the exact same type, quantifiers, and statement as `Challenge.lean`, using only
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace RichWordsOddDisproof

theorem rich_words_odd_disproof (r : ℕ) (hr : 2 ≤ r) :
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
        (p : ℝ) / (q : ℝ) < 1 + 1 / (3 - lam) :=
  rich_words_odd_disproof_proof r hr

end RichWordsOddDisproof
