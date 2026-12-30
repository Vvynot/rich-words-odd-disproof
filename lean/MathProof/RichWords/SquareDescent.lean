module

public import MathProof.RichWords.Richness
import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 2: `00`-Block Synchronization and Orbit-Free Symbolic Square Descent

Establishes `00`-block synchronization and orbit-free symbolic square descent in
`σ_k^T(A)` with flank invariants `LeftFlankOK` and `RightFlankOK`.
-/

namespace RichWordsOddDisproof

/-!
## Section 7: Lemmas 2 & 4 — Critical Exponent Bound and Main Theorem

We prove `AvoidsExpGt (w_odd r) (2 * (R r).length + 3) ((R r).length + 1)` for every
`r ≥ 2`, and combine it with `w_odd_lt`, `w_odd_isInfRich`, `R_length_formula`, and
`lemma5_strict_disproof` to obtain the complete infinite disproof of
Dvořáková–Mol–Pelantová's Conjecture 1.1 for all odd `d = 2r + 1 ≥ 5`.
-/

/-- If `v` has period `p ≥ 1` and `v.length ≥ 2 * p + 1`, then every letter occurring in `v`
    occurs at two indices at distance `p`. -/
lemma hasPeriod_two_occ {α : Type*} {v : List α} {p : ℕ} (hper : HasPeriod v p)
    (hlen : 2 * p + 1 ≤ v.length) {a : α} (ha : a ∈ v) :
    ∃ i₁, i₁ + p < v.length ∧ v[i₁]? = some a ∧ v[i₁ + p]? = some a := by
  rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hvi⟩
  by_cases hlt : i < p
  · refine ⟨i, by omega, by rw [List.getElem?_eq_getElem hi, hvi], ?_⟩
    rw [List.getElem?_eq_getElem (by omega), ← hper.2 i (by omega), hvi]
  · refine ⟨i - p, by omega, ?_, by rw [show i - p + p = i by omega, List.getElem?_eq_getElem hi, hvi]⟩
    rw [List.getElem?_eq_getElem (by omega), hper.2 (i - p) (by omega)]
    have : i - p + p = i := by omega
    simp [this, hvi]

/-- If `[0, 0]` occurs in `v` with period `p ≥ 1` and `v.length ≥ 2 * p + 1`, then `[0, 0]`
    occurs at two indices `i₁` and `i₁ + p` with `i₁ + p + 2 ≤ v.length`. -/
lemma hasPeriod_two_zero_zero {v : List ℕ} {p : ℕ} (hper : HasPeriod v p)
    (hlen : 2 * p + 1 ≤ v.length) (hzz : [0, 0] <:+: v) :
    ∃ i₁, i₁ + p + 2 ≤ v.length ∧
      v[i₁]? = some 0 ∧ v[i₁ + 1]? = some 0 ∧
      v[i₁ + p]? = some 0 ∧ v[i₁ + p + 1]? = some 0 := by
  rcases hzz with ⟨s, t, hst⟩
  have hi2 : s.length + 2 ≤ v.length := by
    have := congrArg List.length hst; simp at this; omega
  have h0 : v[s.length]'(by omega) = 0 := by
    apply getElem_of_getElem?_eq_some
    rw [← hst, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have h1 : v[s.length + 1]'(by omega) = 0 := by
    apply getElem_of_getElem?_eq_some
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
        show s.length + 1 - s.length = 1 by omega]; rfl
  have hp1 : 1 ≤ p := hper.1
  by_cases hlt : s.length < p
  · refine ⟨s.length, by omega,
      by rw [List.getElem?_eq_getElem (by omega), h0],
      by rw [List.getElem?_eq_getElem (by omega), h1],
      by rw [List.getElem?_eq_getElem (by omega), ← hper.2 s.length (by omega), h0],
      by rw [show s.length + p + 1 = s.length + 1 + p by omega, List.getElem?_eq_getElem (by omega),
             ← hper.2 (s.length + 1) (by omega), h1]⟩
  · refine ⟨s.length - p, by omega, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), hper.2 (s.length - p) (by omega)]
      simp [show s.length - p + p = s.length by omega, h0]
    · rw [List.getElem?_eq_getElem (by omega), hper.2 (s.length - p + 1) (by omega)]
      simp [show s.length - p + 1 + p = s.length + 1 by omega, h1]
    · rw [show s.length - p + p = s.length by omega, List.getElem?_eq_getElem (by omega), h0]
    · rw [show s.length - p + p + 1 = s.length + 1 by omega, List.getElem?_eq_getElem (by omega), h1]

/-- **Lemma 7.2 (Case 1):** Any `[0, 0]`-free periodic factor of `renderBlocks r bs ++ [0, 0]`
    satisfies `((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p`. -/
lemma F_avoidsExpGt_no00 {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))} {v : List ℕ}
    (hv : v <:+: renderBlocks r bs ++ [0, 0]) (hno : ¬ ([0, 0] <:+: v))
    {p : ℕ} (hper : HasPeriod v p) :
    ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
  by_cases hle2p : v.length ≤ 2 * p
  · nlinarith [hper.1]
  have hgt : 2 * p + 1 ≤ v.length := by omega
  have hp1 : 1 ≤ p := hper.1
  rcases factor_no_zero_zero_in_block hr hv hno with hlen1 | ⟨b, _, hsub⟩
  · omega
  -- Reduce to `b.1 = false` via `tau r` if needed
  have hPext : ∃ (u : List ℕ), u.length = v.length ∧ HasPeriod u p ∧
      u <:+: [0] ++ Pext r b.2.val ++ [0] := by
    cases hb1 : b.1 with
    | false =>
      refine ⟨v, rfl, hper, ?_⟩
      unfold blockWord at hsub; simpa [hb1] using hsub
    | true =>
      refine ⟨v.map (tau r), by simp, ⟨hper.1, fun i hi => ?_⟩, ?_⟩
      · simp only [List.length_map] at hi
        simp only [List.getElem_map, hper.2 i hi]
      · unfold blockWord at hsub; simp only [hb1, ↓reduceIte] at hsub
        rcases hsub with ⟨s, t, hst⟩
        have h1 := congrArg (List.map (tau r)) hst
        simp only [List.map_append, List.map_cons, List.map_nil, tau_zero, map_tau_invol] at h1
        exact ⟨s.map (tau r), t.map (tau r), h1⟩
  rcases hPext with ⟨u, hu_len, hu_per, hu_inf⟩
  rw [← hu_len]
  have hu_gt : 2 * p + 1 ≤ u.length := by omega
  by_cases hj : b.2.val < 2 * r
  · rw [Pext_lt hj] at hu_inf
    have h0_not_P : 0 ∉ P r b.2.val := fun h => by have := P_mem_bounds hr hj h; omega
    by_cases h0u : 0 ∈ u
    · exfalso
      rcases hasPeriod_two_occ hu_per hu_gt h0u with ⟨i₁, hi₁, hg1, hg2⟩
      rcases hu_inf with ⟨s, t, hst⟩
      have hpos0 : ∀ k, ([0] ++ P r b.2.val ++ [0])[k]? = some 0 →
          k = 0 ∨ k = (P r b.2.val).length + 1 := by
        intro k hk
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hk1 : k ≤ (P r b.2.val).length
          · exfalso
            rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega)] at hk
            exact h0_not_P (List.mem_of_getElem? hk)
          · by_cases hk2 : k = (P r b.2.val).length + 1
            · exact Or.inr hk2
            · rw [List.getElem?_eq_none (by simp; omega)] at hk; simp at hk
      have hget : ∀ k, k < u.length → ([0] ++ P r b.2.val ++ [0])[s.length + k]? = u[k]? := by
        intro k hk
        rw [← hst, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hk]
      have ha1 := hpos0 (s.length + i₁) (by rw [hget i₁ (by omega)]; exact hg1)
      have ha2 := hpos0 (s.length + (i₁ + p)) (by rw [hget (i₁ + p) hi₁]; exact hg2)
      have hlen_u := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_u
      omega
    · -- `0 ∉ u`, so `u <:+: P r b.2.val <+: R r`, contradicting `R_overlapFree hr`!
      exfalso
      rcases hu_inf with ⟨s, t, hst⟩
      have hu_pos : 0 < u.length := by omega
      have hs_pos : 1 ≤ s.length := by
        by_contra h0
        have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs_nil
        have hg := congrArg (fun l => l[0]?) hst
        simp only [List.nil_append, List.cons_append, List.getElem?_cons_zero] at hg
        rw [List.getElem?_append_left hu_pos] at hg
        exact h0u (List.mem_of_getElem? hg)
      have ht_pos : 1 ≤ t.length := by
        by_contra h0
        have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ht_nil
        have hlen_eq := congrArg List.length hst
        simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil] at hlen_eq
        have hg := congrArg (fun l => l[s.length + u.length - 1]?) hst
        have hl : (s ++ u ++ [])[s.length + u.length - 1]? = u[u.length - 1]? := by
          rw [List.append_nil, List.getElem?_append_right (by omega),
              show s.length + u.length - 1 - s.length = u.length - 1 by omega]
        have hr' : ([0] ++ P r b.2.val ++ [0])[s.length + u.length - 1]? = some 0 := by
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [show s.length + u.length - 1 - (1 + (P r b.2.val).length) = 0 by omega]; rfl
        rw [hl, hr'] at hg
        exact h0u (List.mem_of_getElem? hg)
      have hu_in_P : u <:+: P r b.2.val := by
        have h1 := congrArg (fun l => (l.drop 1).dropLast) hst
        have hr_eq : (([0] ++ P r b.2.val ++ [0]).drop 1).dropLast = P r b.2.val := by
          simp
        have hl_eq : ((s ++ u ++ t).drop 1).dropLast = s.drop 1 ++ u ++ t.dropLast := by
          rw [List.append_assoc, List.drop_append_of_le_length hs_pos, ← List.append_assoc,
              List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
        rw [hr_eq, hl_eq] at h1
        exact ⟨s.drop 1, t.dropLast, h1⟩
      have hu_in_R : u <:+: R r := hu_in_P.trans (P_prefix_R hr hj).isInfix
      have := R_overlapFree hr u hu_in_R p hu_per
      omega
  · have hbj : b.2.val = 2 * r := by have := b.2.isLt; omega
    rw [hbj, Pext_top] at hu_inf
    have hrew : [0] ++ Ptop r ++ [0] = [0] ++ R r ++ [0] ++ R r ++ [0] := by
      unfold Ptop; simp [List.append_assoc]
    rw [hrew] at hu_inf
    have h0_not_R : 0 ∉ R r := zero_not_mem_R hr
    by_cases h0u : 0 ∈ u
    · rcases hasPeriod_two_occ hu_per hu_gt h0u with ⟨i₁, hi₁, hg1, hg2⟩
      rcases hu_inf with ⟨s, t, hst⟩
      have hpos0 : ∀ k, ([0] ++ R r ++ [0] ++ R r ++ [0])[k]? = some 0 →
          k = 0 ∨ k = (R r).length + 1 ∨ k = 2 * (R r).length + 2 := by
        intro k hk
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hk1 : k ≤ (R r).length
          · exfalso
            rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega)] at hk
            exact h0_not_R (List.mem_of_getElem? hk)
          · by_cases hk2 : k = (R r).length + 1
            · exact Or.inr (Or.inl hk2)
            · by_cases hk3 : k ≤ 2 * (R r).length + 1
              · exfalso
                rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega)] at hk
                exact h0_not_R (List.mem_of_getElem? hk)
              · by_cases hk4 : k = 2 * (R r).length + 2
                · exact Or.inr (Or.inr hk4)
                · rw [List.getElem?_eq_none (by simp; omega)] at hk; simp at hk
      have hget : ∀ k, k < u.length → ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length + k]? = u[k]? := by
        intro k hk
        rw [← hst, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hk]
      have ha1 := hpos0 (s.length + i₁) (by rw [hget i₁ (by omega)]; exact hg1)
      have ha2 := hpos0 (s.length + (i₁ + p)) (by rw [hget (i₁ + p) hi₁]; exact hg2)
      have hlen_u := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_u
      have hp_eq : p = (R r).length + 1 := by omega
      have hu_le : u.length ≤ 2 * (R r).length + 3 := by omega
      rw [hp_eq]
      nlinarith
    · -- `0 ∉ u`, so `u <:+: R r`, contradicting `R_overlapFree hr`!
      exfalso
      rcases hu_inf with ⟨s, t, hst⟩
      have hu_pos : 0 < u.length := by omega
      have hnot_eq : ∀ k, s.length ≤ k → k < s.length + u.length →
          ([0] ++ R r ++ [0] ++ R r ++ [0])[k]? ≠ some 0 := by
        intro k h1 h2 hk0
        have : u[k - s.length]? = some 0 := by
          rw [← hst, List.append_assoc, List.getElem?_append_right h1,
              List.getElem?_append_left (by omega)] at hk0
          exact hk0
        exact h0u (List.mem_of_getElem? this)
      have hs_ne0 : s.length ≠ 0 := fun h =>
        hnot_eq 0 (by omega) (by omega) (by simp)
      have hmid_not : ¬ (s.length ≤ (R r).length + 1 ∧ (R r).length + 1 < s.length + u.length) := by
        rintro ⟨h1, h2⟩
        apply hnot_eq ((R r).length + 1) h1 h2
        have hrew2 : [0] ++ R r ++ [0] ++ R r ++ [0] = ([0] ++ R r) ++ ([0] ++ R r ++ [0]) := by
          simp [List.append_assoc]
        rw [hrew2, List.getElem?_append_right (by simp)]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [show (R r).length + 1 - (1 + (R r).length) = 0 by omega]; rfl
      have hend_not : s.length + u.length ≤ 2 * (R r).length + 2 := by
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        by_contra hgt'
        apply hnot_eq (2 * (R r).length + 2) (by omega) (by omega)
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [show 2 * (R r).length + 2 - (1 + (R r).length + 1 + (R r).length) = 0 by omega]; rfl
      have hu_in_R : u <:+: R r := by
        by_cases hleft : s.length + u.length ≤ (R r).length + 1
        · refine ⟨(R r).take (s.length - 1), (R r).drop (s.length - 1 + u.length), ?_⟩
          have hslice : ((R r).drop (s.length - 1)).take u.length = u := by
            apply List.ext_getElem
            · simp; omega
            · intro j hj1 hj2
              apply getElem_of_getElem?_eq_some
              rw [List.getElem?_eq_getElem hj1, List.getElem_take, List.getElem_drop]
              have hg := congrArg (fun l => l[s.length + j]?) hst
              have hl : (s ++ u ++ t)[s.length + j]? = some (u[j]'hj2) := by
                rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2]
              have hr' : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length + j]? =
                  some ((R r)[s.length - 1 + j]'(by omega)) := by
                rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega)]
                simp only [List.length_cons, List.length_nil]
                rw [show s.length + j - 1 = s.length - 1 + j by omega,
                    List.getElem?_eq_getElem (by omega)]
              rw [hl, hr'] at hg; exact hg.symm
          calc (R r).take (s.length - 1) ++ u ++ (R r).drop (s.length - 1 + u.length)
              = (R r).take (s.length - 1) ++ ((R r).drop (s.length - 1)).take u.length ++
                  (R r).drop (s.length - 1 + u.length) := by rw [hslice]
            _ = (R r).take (s.length - 1 + u.length) ++ (R r).drop (s.length - 1 + u.length) := by
                  rw [List.take_add]
            _ = R r := List.take_append_drop _ _
        · have hs_ge : (R r).length + 2 ≤ s.length := by omega
          set d := s.length - ((R r).length + 2)
          refine ⟨(R r).take d, (R r).drop (d + u.length), ?_⟩
          have hslice : ((R r).drop d).take u.length = u := by
            apply List.ext_getElem
            · simp; omega
            · intro j hj1 hj2
              apply getElem_of_getElem?_eq_some
              rw [List.getElem?_eq_getElem hj1, List.getElem_take, List.getElem_drop]
              have hg := congrArg (fun l => l[s.length + j]?) hst
              have hl : (s ++ u ++ t)[s.length + j]? = some (u[j]'hj2) := by
                rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2]
              have hr' : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length + j]? =
                  some ((R r)[d + j]'(by omega)) := by
                rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega)]
                simp only [List.length_append, List.length_cons, List.length_nil]
                rw [show s.length + j - (1 + (R r).length + 1) = d + j by dsimp only [d]; omega,
                    List.getElem?_eq_getElem (by omega)]
              rw [hl, hr'] at hg; exact hg.symm
          calc (R r).take d ++ u ++ (R r).drop (d + u.length)
              = (R r).take d ++ ((R r).drop d).take u.length ++ (R r).drop (d + u.length) := by rw [hslice]
            _ = (R r).take (d + u.length) ++ (R r).drop (d + u.length) := by rw [List.take_add]
            _ = R r := List.take_append_drop _ _
      have := R_overlapFree hr u hu_in_R p hu_per
      omega

/-- Helper: letter at offset `d < (blockWord r bs[t]).length` inside `renderBlocks r bs ++ [0, 0]`. -/
lemma renderBlocks_getElem?_in_block {r : ℕ} {bs : List (ElemBlock (2 * r + 1))}
    {t : ℕ} (ht : t < bs.length) {d : ℕ} (hd : d < (blockWord r (bs[t]'ht)).length) :
    (renderBlocks r bs ++ [0, 0])[blockPos r bs t + 2 + d]? =
      some ((blockWord r (bs[t]'ht))[d]'hd) := by
  have hlt : blockPos r bs t + 2 + d < (renderBlocks r bs).length := by
    have h1 := blockPos_succ r ht
    have h2 := blockPos_le_length r bs (t + 1)
    omega
  rw [List.getElem?_append_left hlt]
  have h := flatMap_getElem?_at (fun b => [0, 0] ++ blockWord r b) bs ht (d := 2 + d) (by simp; omega)
  have hlen : (([0, 0] ++ blockWord r (bs[t]'ht))[2 + d]'(by simp; omega)) =
      (blockWord r (bs[t]'ht))[d]'hd := by
    rw [List.getElem_append_right (by simp)]
    simp
  rw [hlen] at h
  simpa [renderBlocks, blockPos, Nat.add_assoc] using h

/-- **Lemma 7.3 (`block_sync_overlap`):** Any periodic factor `v` of `renderBlocks r bs ++ [0, 0]`
    with `[0, 0] <:+: v` and `v.length = 2 * p + O` (`O ≥ 1`) synchronizes with `bs` at a
    minimal block index `s`, block period `q ≥ 1`, maximal matched block count `m ≥ q - 1`,
    and left/right overhangs `l_L, l_R`. -/
lemma block_sync_overlap {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))}
    {pre v suf : List ℕ} (heq : pre ++ v ++ suf = renderBlocks r bs ++ [0, 0])
    {p : ℕ} (hper : HasPeriod v p) (hgt : 2 * p + 1 ≤ v.length) (hzz : [0, 0] <:+: v) :
    let W := renderBlocks r bs ++ [0, 0]
    let a := pre.length
    let L := v.length
    ∃ (s q m : ℕ) (hq1 : 1 ≤ q) (hsqm : s + q + m ≤ bs.length),
      q - 1 ≤ m ∧
      blockPos r bs s ≥ a ∧
      blockPos r bs (s + m) + p + 2 ≤ a + L ∧
      (∀ j ≤ m, blockPos r bs (s + q + j) = blockPos r bs (s + j) + p) ∧
      (∀ j (hj : j < m), bs[s + j]'(by omega) = bs[s + q + j]'(by omega)) ∧
      (let l_L := blockPos r bs s - a
       let l_R := (a + L) - (blockPos r bs (s + q + m) + 2)
       p + (L - 2 * p) = l_L + (blockPos r bs (s + m) - blockPos r bs s) + 2 + l_R ∧
       l_L ≤ (blockWord r (bs[s + q - 1]'(by omega))).length + 1 ∧
       (s = 0 → l_L = 0) ∧
       (∀ (hs1 : 1 ≤ s), l_L ≤ (blockWord r (bs[s - 1]'(by omega))).length + 1) ∧
       (1 ≤ l_L → ∃ (hs1 : 1 ≤ s), (bs[s - 1]'(by omega)).1 = (bs[s + q - 1]'(by omega)).1) ∧
       (s + q + m = bs.length → l_R = 0) ∧
       (∀ (hlt_end : s + q + m < bs.length),
         l_R ≤ (blockWord r (bs[s + m]'(by omega))).length + 1 ∧
         l_R ≤ (blockWord r (bs[s + q + m]'(by omega))).length + 1 ∧
         (1 ≤ l_R → (bs[s + m]'(by omega)).1 = (bs[s + q + m]'(by omega)).1))) := by
  set W := renderBlocks r bs ++ [0, 0]
  set a := pre.length
  set L := v.length
  have haL_le : a + L ≤ W.length := by
    have := congrArg List.length heq; simp only [List.length_append] at this; omega
  have hW_per : ∀ i, a ≤ i → i + p < a + L → W[i]? = W[i + p]? := by
    intro i hi1 hi2
    have h1 : W[i]? = v[i - a]? := by
      rw [← heq, List.append_assoc, List.getElem?_append_right hi1,
          List.getElem?_append_left (by omega)]
    have h2 : W[i + p]? = v[i - a + p]? := by
      rw [← heq, List.append_assoc, List.getElem?_append_right (by omega),
          show i + p - a = i - a + p by omega, List.getElem?_append_left (by omega)]
    rw [h1, h2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some (hper.2 (i - a) (by omega))
  -- Find an initial `[0, 0]` pair in `v`
  rcases hasPeriod_two_zero_zero hper hgt hzz with ⟨i₁, hi₁, hv0, hv1, _, _⟩
  have hW0 : W[a + i₁]? = some 0 := by
    rw [← heq, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]; exact hv0
  have hW1 : W[a + i₁ + 1]? = some 0 := by
    rw [← heq, List.append_assoc, List.getElem?_append_right (by omega),
        show a + i₁ + 1 - a = i₁ + 1 by omega, List.getElem?_append_left (by omega)]; exact hv1
  rcases (renderBlocks_zero_zero_iff hr bs (a + i₁)).mp ⟨hW0, hW1⟩ with ⟨t₁, ht₁, hbt₁⟩
  -- Pick minimal `s ≤ bs.length` with `a ≤ blockPos r bs s`
  have hex_s : ∃ t, t ≤ bs.length ∧ a ≤ blockPos r bs t := ⟨t₁, ht₁, by omega⟩
  classical
  let s := Nat.find hex_s
  have hs_spec : s ≤ bs.length ∧ a ≤ blockPos r bs s := Nat.find_spec hex_s
  have hs_min : ∀ t < s, blockPos r bs t < a := by
    intro t ht
    have hnot := Nat.find_min hex_s ht
    have ht_le : t ≤ bs.length := by omega
    by_contra hge; exact hnot ⟨ht_le, by omega⟩
  have hs_le_t1 : s ≤ t₁ := Nat.find_min' hex_s ⟨ht₁, by omega⟩
  have hbp_s_le_t1 : blockPos r bs s ≤ blockPos r bs t₁ := by
    rcases eq_or_lt_of_le hs_le_t1 with rfl | hlt
    · exact le_refl _
    · exact (blockPos_strictMono hr bs hlt ht₁).le
  have hbp_s_p2 : blockPos r bs s + p + 2 ≤ a + L := by omega
  have hzz_s := (renderBlocks_zero_zero_iff hr bs (blockPos r bs s)).mpr ⟨s, hs_spec.1, rfl⟩
  have hzz_sp : W[blockPos r bs s + p]? = some 0 ∧ W[blockPos r bs s + p + 1]? = some 0 := by
    refine ⟨?_, ?_⟩
    · rw [← hW_per (blockPos r bs s) hs_spec.2 (by omega)]; exact hzz_s.1
    · rw [show blockPos r bs s + p + 1 = blockPos r bs s + 1 + p by omega,
          ← hW_per (blockPos r bs s + 1) (by omega) (by omega)]; exact hzz_s.2
  rcases (renderBlocks_zero_zero_iff hr bs (blockPos r bs s + p)).mp hzz_sp with ⟨t_q, ht_q, hbp_tq⟩
  have hs_lt_tq : s < t_q := by
    by_contra hge
    have hle : blockPos r bs t_q ≤ blockPos r bs s := by
      rcases eq_or_lt_of_le (show t_q ≤ s by omega) with rfl | hlt
      · exact le_refl _
      · exact (blockPos_strictMono hr bs hlt hs_spec.1).le
    have := hper.1; omega
  set q := t_q - s
  have hq1 : 1 ≤ q := by omega
  have hbp_sq : blockPos r bs (s + q) = blockPos r bs s + p := by
    rw [show s + q = t_q by omega, hbp_tq]
  -- Pick maximal `m` with `s + m ≤ bs.length ∧ blockPos r bs (s + m) + p + 2 ≤ a + L`
  have hm_bound : ∀ m', s + m' ≤ bs.length → blockPos r bs (s + m') + p + 2 ≤ a + L →
      ∃ (hsqm' : s + q + m' ≤ bs.length),
      (∀ j ≤ m', blockPos r bs (s + q + j) = blockPos r bs (s + j) + p) ∧
      (∀ j (hj : j < m'), bs[s + j]'(by omega) = bs[s + q + j]'(by omega)) := by
    intro m'
    induction m' with
    | zero =>
      intro _ _
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hbp_sq
      · intro j hj; omega
    | succ k ih =>
      intro hsk hbp_k1
      have hbp_k_lt : blockPos r bs (s + k) < blockPos r bs (s + (k + 1)) :=
        blockPos_strictMono hr bs (by omega) hsk
      rcases ih (by omega) (by omega) with ⟨hsqk_le, hpos_le, hblk_lt⟩
      have hzz_k1 := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (s + (k + 1)))).mpr
        ⟨s + (k + 1), hsk, rfl⟩
      have hbp_s_le_k1 : blockPos r bs s ≤ blockPos r bs (s + (k + 1)) :=
        (blockPos_strictMono hr bs (by omega) hsk).le
      have hzz_k1p : W[blockPos r bs (s + (k + 1)) + p]? = some 0 ∧
          W[blockPos r bs (s + (k + 1)) + p + 1]? = some 0 := by
        refine ⟨?_, ?_⟩
        · rw [← hW_per (blockPos r bs (s + (k + 1))) (by omega) (by omega)]; exact hzz_k1.1
        · rw [show blockPos r bs (s + (k + 1)) + p + 1 = blockPos r bs (s + (k + 1)) + 1 + p by omega,
              ← hW_per (blockPos r bs (s + (k + 1)) + 1) (by omega) (by omega)]; exact hzz_k1.2
      rcases (renderBlocks_zero_zero_iff hr bs (blockPos r bs (s + (k + 1)) + p)).mp hzz_k1p with
        ⟨u, hu_le, hbp_u⟩
      have hpos_k := hpos_le k (le_refl k)
      have hsqk_lt_u : s + q + k < u := by
        by_contra hge
        have hle : blockPos r bs u ≤ blockPos r bs (s + q + k) := by
          rcases eq_or_lt_of_le (show u ≤ s + q + k by omega) with rfl | hlt
          · exact le_refl _
          · exact (blockPos_strictMono hr bs hlt hsqk_le).le
        omega
      have hu_eq : u = s + q + (k + 1) := by
        by_contra hne
        have hlt1 : s + q + k + 1 < u := by omega
        have h1 := blockPos_strictMono hr bs (t₁ := s + q + k) (t₂ := s + q + k + 1) (by omega) (by omega)
        have h2 := blockPos_strictMono hr bs hlt1 hu_le
        have hzz_mid := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (s + q + k + 1))).mpr
          ⟨s + q + k + 1, by omega, rfl⟩
        set midp := blockPos r bs (s + q + k + 1) - p
        have hmidp_add : midp + p = blockPos r bs (s + q + k + 1) := by omega
        have hbp_s_le_k : blockPos r bs s ≤ blockPos r bs (s + k) := by
          by_cases hk0 : k = 0
          · subst hk0; exact le_refl _
          · exact (blockPos_strictMono hr bs (by omega) (by omega)).le
        have hzz_sub : W[midp]? = some 0 ∧ W[midp + 1]? = some 0 := by
          refine ⟨?_, ?_⟩
          · rw [hW_per midp (by omega) (by omega), hmidp_add]; exact hzz_mid.1
          · rw [hW_per (midp + 1) (by omega) (by omega),
                show midp + 1 + p = blockPos r bs (s + q + k + 1) + 1 by omega]; exact hzz_mid.2
        rcases (renderBlocks_zero_zero_iff hr bs midp).mp hzz_sub with ⟨w, hw_le, hbp_w⟩
        have hw_gt : s + k < w := by
          by_contra hge
          have hle : blockPos r bs w ≤ blockPos r bs (s + k) := by
            rcases eq_or_lt_of_le (show w ≤ s + k by omega) with rfl | hlt
            · exact le_refl _
            · exact (blockPos_strictMono hr bs hlt (by omega)).le
          omega
        have hw_lt : w < s + (k + 1) := by
          by_contra hge
          have hle : blockPos r bs (s + (k + 1)) ≤ blockPos r bs w := by
            rcases eq_or_lt_of_le (show s + (k + 1) ≤ w by omega) with rfl | hlt
            · exact le_refl _
            · exact (blockPos_strictMono hr bs hlt hw_le).le
          omega
        omega
      subst hu_eq
      have hblk_k : bs[s + k]'(by omega) = bs[s + q + k]'(by omega) := by
        apply blockWord_injective hr
        have hlen_eq : (blockWord r (bs[s + k]'(by omega))).length =
            (blockWord r (bs[s + q + k]'(by omega))).length := by
          have h1 := blockPos_succ r (bs := bs) (t := s + k) (by omega)
          have h2 := blockPos_succ r (bs := bs) (t := s + q + k) (by omega)
          rw [show s + k + 1 = s + (k + 1) by omega] at h1
          rw [show s + q + k + 1 = s + q + (k + 1) by omega] at h2
          omega
        have hbp_s_le_k : blockPos r bs s ≤ blockPos r bs (s + k) := by
          by_cases hk0 : k = 0
          · subst hk0; exact le_refl _
          · exact (blockPos_strictMono hr bs (by omega) (by omega)).le
        apply List.ext_getElem hlen_eq
        intro d hd1 hd2
        have h1 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s + k) (by omega) hd1
        have h2 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s + q + k) (by omega) hd2
        have hsucc1 := blockPos_succ r (bs := bs) (t := s + k) (by omega)
        have hper_d := hW_per (blockPos r bs (s + k) + 2 + d) (by omega) (by
          rw [show s + k + 1 = s + (k + 1) by omega] at hsucc1; omega)
        rw [show blockPos r bs (s + k) + 2 + d + p = blockPos r bs (s + q + k) + 2 + d by omega] at hper_d
        rw [h1, h2] at hper_d
        exact Option.some.inj hper_d
      refine ⟨hu_le, ?_, ?_⟩
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hbp_u.symm
        · exact hpos_le j (by omega)
      · intro j hj
        rcases (show j = k ∨ j < k by omega) with rfl | hlt
        · exact hblk_k
        · exact hblk_lt j hlt
  -- Find maximal `m` via largest `m ≤ bs.length - s`
  have hex_max : ∃ m, s + m ≤ bs.length ∧ blockPos r bs (s + m) + p + 2 ≤ a + L ∧
      (∀ m', s + m' ≤ bs.length → blockPos r bs (s + m') + p + 2 ≤ a + L → m' ≤ m) := by
    -- Strong downward induction from `bs.length - s`
    suffices ∀ N, (∃ m ≤ N, s + m ≤ bs.length ∧ blockPos r bs (s + m) + p + 2 ≤ a + L) →
        ∃ m ≤ N, s + m ≤ bs.length ∧ blockPos r bs (s + m) + p + 2 ≤ a + L ∧
          (∀ m' ≤ N, s + m' ≤ bs.length → blockPos r bs (s + m') + p + 2 ≤ a + L → m' ≤ m) by
      rcases this (bs.length - s) ⟨0, Nat.zero_le _, by omega, by simpa using hbp_s_p2⟩ with
        ⟨m, _, h1, h2, hmax⟩
      exact ⟨m, h1, h2, fun m' h1' h2' => hmax m' (by omega) h1' h2'⟩
    intro N
    induction N with
    | zero =>
      rintro ⟨m, hm0, h1, h2⟩
      have hm : m = 0 := by omega
      subst hm
      exact ⟨0, le_refl _, h1, h2, fun m' hm' _ _ => by omega⟩
    | succ N ih =>
      intro hex
      by_cases htop : s + (N + 1) ≤ bs.length ∧ blockPos r bs (s + (N + 1)) + p + 2 ≤ a + L
      · exact ⟨N + 1, le_refl _, htop.1, htop.2, fun m' hm' _ _ => hm'⟩
      · rcases hex with ⟨m, hmN, h1, h2⟩
        have hm_le : m ≤ N := by
          by_contra hgt'
          have hmeq : m = N + 1 := by omega
          exact htop ⟨by simpa [hmeq] using h1, by simpa [hmeq] using h2⟩
        rcases ih ⟨m, hm_le, h1, h2⟩ with ⟨m0, hm0, ha0, hb0, hmax0⟩
        refine ⟨m0, by omega, ha0, hb0, fun m' hm' h1' h2' => ?_⟩
        by_cases htop' : m' = N + 1
        · subst htop'; exact absurd ⟨h1', h2'⟩ htop
        · exact hmax0 m' (by omega) h1' h2'
  rcases hex_max with ⟨m, hsm_le, hbp_sm_p2, hm_max⟩
  rcases hm_bound m hsm_le hbp_sm_p2 with ⟨hsqm_le, hpos_m, hblk_m⟩
  -- Left overhang properties
  set l_L := blockPos r bs s - a
  set l_R := (a + L) - (blockPos r bs (s + q + m) + 2)
  have hbp_sqm := hpos_m m (le_refl m)
  have hbp_s_le_sm : blockPos r bs s ≤ blockPos r bs (s + m) := by
    by_cases hm0 : m = 0
    · subst hm0; exact le_refl _
    · exact (blockPos_strictMono hr bs (by omega) hsm_le).le
  have hident : p + (L - 2 * p) = l_L + (blockPos r bs (s + m) - blockPos r bs s) + 2 + l_R := by
    omega
  have hlL_le_sq1 : l_L ≤ (blockWord r (bs[s + q - 1]'(by omega))).length + 1 := by
    by_contra hgt'
    have hsucc_sq := blockPos_succ r (bs := bs) (t := s + q - 1) (by omega)
    rw [show s + q - 1 + 1 = s + q by omega] at hsucc_sq
    set pos_pre := blockPos r bs (s + q - 1) - p
    have hle_pre : a ≤ pos_pre := by omega
    have hlt_s : pos_pre < blockPos r bs s := by omega
    have hzz_sq1 := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (s + q - 1))).mpr
      ⟨s + q - 1, by omega, rfl⟩
    have hzz_pre : W[pos_pre]? = some 0 ∧ W[pos_pre + 1]? = some 0 := by
      refine ⟨?_, ?_⟩
      · rw [hW_per pos_pre hle_pre (by omega), show pos_pre + p = blockPos r bs (s + q - 1) by omega]
        exact hzz_sq1.1
      · rw [hW_per (pos_pre + 1) (by omega) (by omega),
            show pos_pre + 1 + p = blockPos r bs (s + q - 1) + 1 by omega]
        exact hzz_sq1.2
    rcases (renderBlocks_zero_zero_iff hr bs pos_pre).mp hzz_pre with ⟨t', ht', hbp_t'⟩
    have ht'_lt : t' < s := by
      by_contra hge
      have hle : blockPos r bs s ≤ blockPos r bs t' := by
        rcases eq_or_lt_of_le (show s ≤ t' by omega) with rfl | hlt
        · exact le_refl _
        · exact (blockPos_strictMono hr bs hlt ht').le
      omega
    have := hs_min t' ht'_lt
    omega
  have hlL_s0 : s = 0 → l_L = 0 := by
    intro hs0; rw [hs0, blockPos_zero] at hs_spec; dsimp only [l_L]; rw [hs0, blockPos_zero]; omega
  have hlL_s1 : ∀ (hs1 : 1 ≤ s), l_L ≤ (blockWord r (bs[s - 1]'(by omega))).length + 1 := by
    intro hs1
    have hmin := hs_min (s - 1) (by omega)
    have hsucc := blockPos_succ r (bs := bs) (t := s - 1) (by omega)
    rw [show s - 1 + 1 = s by omega] at hsucc
    omega
  have hlL_side : 1 ≤ l_L → ∃ (hs1 : 1 ≤ s), (bs[s - 1]'(by omega)).1 = (bs[s + q - 1]'(by omega)).1 := by
    intro hl1
    have hs1 : 1 ≤ s := by
      by_contra h0; exact absurd (hlL_s0 (by omega)) (by omega)
    refine ⟨hs1, ?_⟩
    have hsucc1 := blockPos_succ r (bs := bs) (t := s - 1) (by omega)
    rw [show s - 1 + 1 = s by omega] at hsucc1
    have hsucc2 := blockPos_succ r (bs := bs) (t := s + q - 1) (by omega)
    rw [show s + q - 1 + 1 = s + q by omega] at hsucc2
    have hpos1 : 0 < (blockWord r (bs[s - 1]'(by omega))).length := blockWord_length_pos hr _
    have hpos2 : 0 < (blockWord r (bs[s + q - 1]'(by omega))).length := blockWord_length_pos hr _
    have hg1 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s - 1) (by omega)
      (d := (blockWord r (bs[s - 1]'(by omega))).length - 1) (by omega)
    have hg2 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s + q - 1) (by omega)
      (d := (blockWord r (bs[s + q - 1]'(by omega))).length - 1) (by omega)
    rw [show blockPos r bs (s - 1) + 2 + ((blockWord r (bs[s - 1]'(by omega))).length - 1) =
        blockPos r bs s - 1 by omega] at hg1
    rw [show blockPos r bs (s + q - 1) + 2 + ((blockWord r (bs[s + q - 1]'(by omega))).length - 1) =
        blockPos r bs (s + q) - 1 by omega] at hg2
    have hpeq := hW_per (blockPos r bs s - 1) (by omega) (by omega)
    rw [show blockPos r bs s - 1 + p = blockPos r bs (s + q) - 1 by omega] at hpeq
    rw [hg1, hg2, blockWord_getElem_last hr, blockWord_getElem_last hr] at hpeq
    have heq' := Option.some.inj hpeq
    cases h1 : (bs[s - 1]'(by omega)).1 <;> cases h2 : (bs[s + q - 1]'(by omega)).1 <;>
      simp [h1, h2] at heq' ⊢ <;> omega
  -- Right overhang properties
  have hlR_end : s + q + m = bs.length → l_R = 0 := by
    intro hend
    have hWlen : W.length = blockPos r bs bs.length + 2 := by
      rw [blockPos_last]; simp [W]
    dsimp only [l_R]; rw [hend]; omega
  have hlR_mid : ∀ (hlt_end : s + q + m < bs.length),
      l_R ≤ (blockWord r (bs[s + m]'(by omega))).length + 1 ∧
      l_R ≤ (blockWord r (bs[s + q + m]'(by omega))).length + 1 ∧
      (1 ≤ l_R → (bs[s + m]'(by omega)).1 = (bs[s + q + m]'(by omega)).1) := by
    intro hlt_end
    have h1 : l_R ≤ (blockWord r (bs[s + m]'(by omega))).length + 1 := by
      by_contra hgt'
      have hsucc := blockPos_succ r (bs := bs) (t := s + m) (by omega)
      have hle_max := hm_max (m + 1) (by omega) (by rw [show s + (m + 1) = s + m + 1 by omega]; omega)
      omega
    have h2 : l_R ≤ (blockWord r (bs[s + q + m]'(by omega))).length + 1 := by
      by_contra hgt'
      have hsucc := blockPos_succ r (bs := bs) (t := s + q + m) hlt_end
      have hzz_next := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (s + q + m + 1))).mpr
        ⟨s + q + m + 1, by omega, rfl⟩
      set pos_sub := blockPos r bs (s + q + m + 1) - p
      have hzz_sub : W[pos_sub]? = some 0 ∧ W[pos_sub + 1]? = some 0 := by
        refine ⟨?_, ?_⟩
        · rw [hW_per pos_sub (by omega) (by omega),
              show pos_sub + p = blockPos r bs (s + q + m + 1) by omega]; exact hzz_next.1
        · rw [hW_per (pos_sub + 1) (by omega) (by omega),
              show pos_sub + 1 + p = blockPos r bs (s + q + m + 1) + 1 by omega]; exact hzz_next.2
      rcases (renderBlocks_zero_zero_iff hr bs pos_sub).mp hzz_sub with ⟨w, hw_le, hbp_w⟩
      have hw_gt : s + m < w := by
        by_contra hge
        have hle : blockPos r bs w ≤ blockPos r bs (s + m) := by
          rcases eq_or_lt_of_le (show w ≤ s + m by omega) with rfl | hlt
          · exact le_refl _
          · exact (blockPos_strictMono hr bs hlt (by omega)).le
        omega
      have hbp_m1_le : blockPos r bs (s + (m + 1)) ≤ blockPos r bs w := by
        rcases eq_or_lt_of_le (show s + (m + 1) ≤ w by omega) with rfl | hlt
        · exact le_refl _
        · exact (blockPos_strictMono hr bs hlt hw_le).le
      have hle_max := hm_max (m + 1) (by omega) (by omega)
      omega
    have h3 : 1 ≤ l_R → (bs[s + m]'(by omega)).1 = (bs[s + q + m]'(by omega)).1 := by
      intro hl1
      have hg1 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s + m) (by omega)
        (d := 0) (blockWord_length_pos hr _)
      have hg2 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := s + q + m) hlt_end
        (d := 0) (blockWord_length_pos hr _)
      simp only [Nat.add_zero] at hg1 hg2
      have hpeq := hW_per (blockPos r bs (s + m) + 2) (by omega) (by omega)
      rw [show blockPos r bs (s + m) + 2 + p = blockPos r bs (s + q + m) + 2 by omega] at hpeq
      rw [hg1, hg2, blockWord_getElem_zero hr, blockWord_getElem_zero hr] at hpeq
      have heq' := Option.some.inj hpeq
      cases h1' : (bs[s + m]'(by omega)).1 <;> cases h2' : (bs[s + q + m]'(by omega)).1 <;>
        simp [h1', h2'] at heq' ⊢ <;> omega
    exact ⟨h1, h2, h3⟩
  -- Deduce `q - 1 ≤ m`!
  have hm_ge : q - 1 ≤ m := by
    by_contra hlt_m
    have hle_q2 : s + m + 1 ≤ s + q - 1 := by omega
    have hsucc_m := blockPos_succ r (bs := bs) (t := s + m) (by omega)
    have hsucc_q1 := blockPos_succ r (bs := bs) (t := s + q - 1) (by omega)
    rw [show s + q - 1 + 1 = s + q by omega] at hsucc_q1
    have hbp_mid : blockPos r bs (s + m + 1) ≤ blockPos r bs (s + q - 1) := by
      rcases eq_or_lt_of_le hle_q2 with heq' | hlt'
      · rw [heq']
      · exact (blockPos_strictMono hr bs hlt' (by omega)).le
    have hlR_le_m : l_R ≤ (blockWord r (bs[s + m]'(by omega))).length + 1 := by
      by_cases hend : s + q + m = bs.length
      · rw [hlR_end hend]; omega
      · exact (hlR_mid (by omega)).1
    omega
  exact ⟨s, q, m, hq1, hsqm_le, hm_ge, hs_spec.2, hbp_sm_p2, hpos_m, hblk_m,
    hident, hlL_le_sq1, hlL_s0, hlL_s1, hlL_side, hlR_end, hlR_mid⟩

/-- **ValidZ Block Adjacency Theorem:** In `bs = expandWord k hk z` (for any `ValidZ k hk z`),
    two consecutive blocks `bs[t]` and `bs[t + 1]` have the SAME side `.1` if and only if
    they are the two halves of a single `.A` or `.B` symbol in `z`!
    In particular:
    (1) `bs[t].1 = bs[t + 1].1 → bs[t] = bs[t + 1] ∧ bs[t].2.val = k - 1`,
    (2) no 3 consecutive blocks have the same side,
    (3) among any 2 consecutive blocks, at least one has `.2.val = k - 1`. -/
lemma expandWord_same_side_iff {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z)
    {t : ℕ} (ht : t + 1 < (expandWord k hk z).length) :
    ((expandWord k hk z)[t]'(by omega)).1 = ((expandWord k hk z)[t + 1]'ht).1 ↔
      ∃ (p : ℕ) (hp : p < z.length),
        t = (expandWord k hk (z.take p)).length ∧ (z[p]'hp = .A ∨ z[p]'hp = .B) := by
  set bs := expandWord k hk z
  have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (expandSym k hk (z[p]'hp)).length),
      bs[(expandWord k hk (z.take p)).length + d]? = some ((expandSym k hk (z[p]'hp))[d]'hd) :=
    fun p hp d hd => flatMap_getElem?_at (expandSym k hk) z hp hd
  have hstep : ∀ (p : ℕ) (hp : p < z.length),
      (expandWord k hk (z.take (p + 1))).length =
        (expandWord k hk (z.take p)).length + (expandSym k hk (z[p]'hp)).length := by
    intro p hp
    rw [List.take_succ_eq_append_getElem hp, expandWord_append, List.length_append]
    simp [expandWord]
  constructor
  · intro hside
    rcases expandWord_locate z (show t < bs.length by omega) with ⟨p, hp, d, hd, ht_eq, hgt⟩
    have hbt : bs[t]'(by omega) = (expandSym k hk (z[p]'hp))[d]'hd :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hgt])
    cases hzp : z[p]'hp with
    | A =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · exact ⟨p, hp, by omega, Or.inl hzp⟩
      · exfalso
        -- `t + 1` is start of `z[p + 1]`
        have hp1 : p + 1 < z.length := by
          by_contra hge
          have hlast : (expandWord k hk (z.take (p + 1))).length = bs.length := by
            rw [List.take_of_length_le (by omega)]
          have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs
          omega
        have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
          have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs; omega
        have hgt1 := hget_at (p + 1) hp1 0 (by cases z[p + 1]'hp1 <;> simp [expandSym])
        rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
        have hbt1 := Option.some.inj hgt1
        rw [hbt, hbt1] at hside
        cases hzp1 : z[p + 1]'hp1 with
        | A => exact hz.no_AA p ⟨by rw [List.getElem?_eq_getElem hp, hzp], by rw [List.getElem?_eq_getElem hp1, hzp1]⟩
        | alpha j =>
          have hfl := (hz.alpha_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.1
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hp, hzp] at hfl; simp at hfl
        | B => simp [hzp, hzp1, expandSym] at hside
        | beta j => simp [hzp, hzp1, expandSym] at hside
    | B =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · exact ⟨p, hp, by omega, Or.inr hzp⟩
      · exfalso
        have hp1 : p + 1 < z.length := by
          by_contra hge
          have hlast : (expandWord k hk (z.take (p + 1))).length = bs.length := by
            rw [List.take_of_length_le (by omega)]
          have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs
          omega
        have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
          have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs; omega
        have hgt1 := hget_at (p + 1) hp1 0 (by cases z[p + 1]'hp1 <;> simp [expandSym])
        rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
        have hbt1 := Option.some.inj hgt1
        rw [hbt, hbt1] at hside
        cases hzp1 : z[p + 1]'hp1 with
        | B => exact hz.no_BB p ⟨by rw [List.getElem?_eq_getElem hp, hzp], by rw [List.getElem?_eq_getElem hp1, hzp1]⟩
        | beta j =>
          have hfl := (hz.beta_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.1
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hp, hzp] at hfl; simp at hfl
        | A => simp [hzp, hzp1, expandSym] at hside
        | alpha j => simp [hzp, hzp1, expandSym] at hside
    | beta j =>
      exfalso
      simp only [hzp, expandSym, List.length_singleton] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      have hfl := (hz.beta_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
      have hp1 : p + 1 < z.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
      have hzp1 : z[p + 1]'hp1 = .A := getElem_of_getElem?_eq_some hp1 hfl
      have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
        have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs; omega
      have hgt1 := hget_at (p + 1) hp1 0 (by rw [hzp1]; simp [expandSym])
      rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
      have hbt1 := Option.some.inj hgt1
      rw [hbt, hbt1] at hside
      simp [hzp, hzp1, expandSym] at hside
    | alpha j =>
      exfalso
      simp only [hzp, expandSym, List.length_singleton] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      have hfl := (hz.alpha_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
      have hp1 : p + 1 < z.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
      have hzp1 : z[p + 1]'hp1 = .B := getElem_of_getElem?_eq_some hp1 hfl
      have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
        have hs := hstep p hp; rw [hzp] at hs; simp [expandSym] at hs; omega
      have hgt1 := hget_at (p + 1) hp1 0 (by rw [hzp1]; simp [expandSym])
      rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
      have hbt1 := Option.some.inj hgt1
      rw [hbt, hbt1] at hside
      simp [hzp, hzp1, expandSym] at hside
  · rintro ⟨p, hp, ht_eq, hAB⟩
    rcases hAB with hA | hB
    · have hg0 := hget_at p hp 0 (by rw [hA]; simp [expandSym])
      have hg1 := hget_at p hp 1 (by rw [hA]; simp [expandSym])
      rw [Nat.add_zero, ← ht_eq, List.getElem?_eq_getElem (by omega)] at hg0
      rw [← ht_eq, List.getElem?_eq_getElem ht] at hg1
      rw [Option.some.inj hg0, Option.some.inj hg1]; simp [hA, expandSym]
    · have hg0 := hget_at p hp 0 (by rw [hB]; simp [expandSym])
      have hg1 := hget_at p hp 1 (by rw [hB]; simp [expandSym])
      rw [Nat.add_zero, ← ht_eq, List.getElem?_eq_getElem (by omega)] at hg0
      rw [← ht_eq, List.getElem?_eq_getElem ht] at hg1
      rw [Option.some.inj hg0, Option.some.inj hg1]; simp [hB, expandSym]

lemma expandWord_same_side_props {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z) :
    (∀ t (ht : t + 1 < (expandWord k hk z).length),
      ((expandWord k hk z)[t]'(by omega)).1 = ((expandWord k hk z)[t + 1]'ht).1 →
        (expandWord k hk z)[t]'(by omega) = (expandWord k hk z)[t + 1]'ht ∧
        ((expandWord k hk z)[t]'(by omega)).2.val = k - 1) ∧
    (∀ t (ht : t + 2 < (expandWord k hk z).length),
      ¬ (((expandWord k hk z)[t]'(by omega)).1 = ((expandWord k hk z)[t + 1]'(by omega)).1 ∧
         ((expandWord k hk z)[t + 1]'(by omega)).1 = ((expandWord k hk z)[t + 2]'ht).1)) ∧
    (∀ t (ht : t + 1 < (expandWord k hk z).length),
      ((expandWord k hk z)[t]'(by omega)).2.val = k - 1 ∨
      ((expandWord k hk z)[t + 1]'ht).2.val = k - 1) := by
  set bs := expandWord k hk z
  have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (expandSym k hk (z[p]'hp)).length),
      bs[(expandWord k hk (z.take p)).length + d]? = some ((expandSym k hk (z[p]'hp))[d]'hd) :=
    fun p hp d hd => flatMap_getElem?_at (expandSym k hk) z hp hd
  have h1 : ∀ t (ht : t + 1 < bs.length), (bs[t]'(by omega)).1 = (bs[t + 1]'ht).1 →
      bs[t]'(by omega) = bs[t + 1]'ht ∧ (bs[t]'(by omega)).2.val = k - 1 := by
    intro t ht hs
    rcases (expandWord_same_side_iff hz ht).mp hs with ⟨p, hp, ht_eq, hA | hB⟩
    · have hg0 := hget_at p hp 0 (by rw [hA]; simp [expandSym])
      have hg1 := hget_at p hp 1 (by rw [hA]; simp [expandSym])
      rw [Nat.add_zero, ← ht_eq, List.getElem?_eq_getElem (by omega)] at hg0
      rw [← ht_eq, List.getElem?_eq_getElem ht] at hg1
      rw [Option.some.inj hg0, Option.some.inj hg1]; simp [hA, expandSym]
    · have hg0 := hget_at p hp 0 (by rw [hB]; simp [expandSym])
      have hg1 := hget_at p hp 1 (by rw [hB]; simp [expandSym])
      rw [Nat.add_zero, ← ht_eq, List.getElem?_eq_getElem (by omega)] at hg0
      rw [← ht_eq, List.getElem?_eq_getElem ht] at hg1
      rw [Option.some.inj hg0, Option.some.inj hg1]; simp [hB, expandSym]
  have h2 : ∀ t (ht : t + 2 < bs.length),
      ¬ ((bs[t]'(by omega)).1 = (bs[t + 1]'(by omega)).1 ∧
         (bs[t + 1]'(by omega)).1 = (bs[t + 2]'ht).1) := by
    intro t ht ⟨hs1, hs2⟩
    rcases (expandWord_same_side_iff hz (t := t) (by change t + 1 < bs.length; omega)).mp hs1 with ⟨p1, hp1, ht1, hAB1⟩
    rcases (expandWord_same_side_iff hz ht).mp hs2 with ⟨p2, hp2, ht2, _⟩
    have hstep : (expandWord k hk (z.take (p1 + 1))).length = t + 2 := by
      rw [List.take_succ_eq_append_getElem hp1, expandWord_append, List.length_append, ← ht1]
      rcases hAB1 with hA | hB
      · rw [hA]; simp [expandWord, expandSym]
      · rw [hB]; simp [expandWord, expandSym]
    have hp_lt : p1 < p2 := by
      by_contra hge
      have hle : (expandWord k hk (z.take p2)).length ≤ (expandWord k hk (z.take p1)).length := by
        have hsub : z.take p2 <+: z.take p1 := by
          refine ⟨(z.take p1).drop p2, ?_⟩
          have : (z.take p1).take p2 = z.take p2 := by rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← this, List.take_append_drop]
        rcases hsub with ⟨u, hu⟩
        rw [← hu, expandWord_append, List.length_append]; omega
      omega
    have hle2 : (expandWord k hk (z.take (p1 + 1))).length ≤ (expandWord k hk (z.take p2)).length := by
      have hsub : z.take (p1 + 1) <+: z.take p2 := by
        refine ⟨(z.take p2).drop (p1 + 1), ?_⟩
        have : (z.take p2).take (p1 + 1) = z.take (p1 + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [← this, List.take_append_drop]
      rcases hsub with ⟨u, hu⟩
      rw [← hu, expandWord_append, List.length_append]; omega
    omega
  have h3 : ∀ t (ht : t + 1 < bs.length),
      (bs[t]'(by omega)).2.val = k - 1 ∨ (bs[t + 1]'ht).2.val = k - 1 := by
    intro t ht
    rcases expandWord_locate z (show t < bs.length by omega) with ⟨p, hp, d, hd, ht_eq, hgt⟩
    have hbt : bs[t]'(by omega) = (expandSym k hk (z[p]'hp))[d]'hd :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hgt])
    cases hzp : z[p]'hp with
    | A =>
      left; rw [hbt]
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [hzp, expandSym]
    | B =>
      left; rw [hbt]
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [hzp, expandSym]
    | beta j =>
      right
      simp only [hzp, expandSym, List.length_singleton] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      have hfl := (hz.beta_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
      have hp1 : p + 1 < z.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
      have hzp1 : z[p + 1]'hp1 = .A := getElem_of_getElem?_eq_some hp1 hfl
      have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
        rw [List.take_succ_eq_append_getElem hp, expandWord_append, List.length_append, ht_eq]
        simp [expandWord, hzp, expandSym]
      have hgt1 := hget_at (p + 1) hp1 0 (by rw [hzp1]; simp [expandSym])
      rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
      rw [Option.some.inj hgt1]; simp [hzp1, expandSym]
    | alpha j =>
      right
      simp only [hzp, expandSym, List.length_singleton] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      have hfl := (hz.alpha_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
      have hp1 : p + 1 < z.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
      have hzp1 : z[p + 1]'hp1 = .B := getElem_of_getElem?_eq_some hp1 hfl
      have ht1_eq : t + 1 = (expandWord k hk (z.take (p + 1))).length := by
        rw [List.take_succ_eq_append_getElem hp, expandWord_append, List.length_append, ht_eq]
        simp [expandWord, hzp, expandSym]
      have hgt1 := hget_at (p + 1) hp1 0 (by rw [hzp1]; simp [expandSym])
      rw [Nat.add_zero, ← ht1_eq, List.getElem?_eq_getElem ht] at hgt1
      rw [Option.some.inj hgt1]; simp [hzp1, expandSym]
  exact ⟨h1, h2, h3⟩

/-- Helper: `Lval r (k + t) = (piWord r (sigmaIter k hk t [.A])).length = (piWord r (sigmaIter k hk t [.B])).length`. -/
lemma piWord_sigmaIter_A_length (r t : ℕ) :
    (piWord r (sigmaIter (2 * r + 1) (by omega) t [.A])).length = Lval r (2 * r + 1 + t) := by
  rw [(piWord_sigmaIter_A_and_beta0 r t).1]; unfold Lval; simp [Nat.add_comm]; omega

lemma piWord_sigmaIter_B_length (r t : ℕ) :
    (piWord r (sigmaIter (2 * r + 1) (by omega) t [.B])).length = Lval r (2 * r + 1 + t) := by
  have hB : sigmaIter (2 * r + 1) (by omega) t [.B] =
      (sigmaIter (2 * r + 1) (by omega) t [.A]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rw [hB, piWord_map_flip, List.length_map, piWord_sigmaIter_A_length]

/-- **Flanking Block Distance Lower Bound:** In `z = sigmaIter k hk T [.A]`, `bs = expandWord k hk z`,
    if `bs[t] = (side, j)` with `j < 2 * r`, and `bs[t']` has `bs[t'].1 = side` and `bs[t'].2.val > j`
    (with `t' ≠ t`), then `|blockPos r bs t' - blockPos r bs t| ≥ Lval r (2 * r + 1 + j)`. -/
lemma flanking_block_dist_ge {r T : ℕ} (hr : 2 ≤ r) {t t' : ℕ}
    (ht : t < (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (ht' : t' < (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (hside : ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[t]'ht).1 =
             ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[t']'ht').1)
    (hj_lt : ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[t]'ht).2.val <
             ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[t']'ht').2.val) :
    let k := 2 * r + 1
    let bs := expandWord k (by omega) (sigmaIter k (by omega) T [.A])
    let j := (bs[t]'ht).2.val
    (t < t' → Lval r (k + j) ≤ blockPos r bs t' - blockPos r bs t) ∧
    (t' < t → Lval r (k + j) ≤ blockPos r bs t - blockPos r bs t') := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  set z := sigmaIter k hk T [.A]
  set bs := expandWord k hk z
  set j := (bs[t]'ht).2.val
  have hj_lt_2r : j < 2 * r := by
    have := (bs[t']'ht').2.isLt; omega
  rcases expandWord_locate z ht with ⟨p, hp, d, hd, ht_eq, hgt⟩
  rcases expandWord_locate z ht' with ⟨p', hp', d', hd', ht'_eq, hgt'⟩
  have hbt : bs[t]'ht = (expandSym k hk (z[p]'hp))[d]'hd :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem ht, hgt])
  have hbt' : bs[t']'ht' = (expandSym k hk (z[p']'hp'))[d']'hd' :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem ht', hgt'])
  have hbp_exp : ∀ m, blockPos r bs (expandWord k hk (z.take m)).length = (piWord r (z.take m)).length := by
    intro m
    unfold blockPos
    have hpre : expandWord k hk (z.take m) <+: bs := by
      refine ⟨expandWord k hk (z.drop m), ?_⟩
      rw [← expandWord_append, List.take_append_drop]
    rcases hpre with ⟨rest, hrest⟩
    have htk : bs.take (expandWord k hk (z.take m)).length = expandWord k hk (z.take m) := by
      conv_lhs => rw [← hrest, List.take_left]
    rw [htk, ← piWord_eq_renderBlocks]
  have hfl := sigmaIter_A_flanking k hk T
  have hQlt := sigmaIter_A_Q_level_lt k hk (show j ≤ k by omega)
  cases hzp : z[p]'hp with
  | A =>
    exfalso; dsimp only [j] at hj_lt_2r; rw [hbt] at hj_lt_2r
    simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [hzp, expandSym, k] at hj_lt_2r
  | B =>
    exfalso; dsimp only [j] at hj_lt_2r; rw [hbt] at hj_lt_2r
    simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [hzp, expandSym, k] at hj_lt_2r
  | beta jfin =>
    simp only [hzp, expandSym, List.length_singleton] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hj_eq : j = jfin.val := by simp [j, hbt, hzp, expandSym]
    have hzp_get : z[p]? = some (.beta jfin) := by rw [List.getElem?_eq_getElem hp, hzp]
    rcases hfl.1 p jfin hzp_get with ⟨hw_le, hleft, hright⟩
    set w := sigmaIter k hk jfin.val [.A]
    change (z.drop (p - w.length)).take w.length = w at hleft
    change (z.drop (p + 1)).take w.length = w at hright
    -- `z[p']` is NOT in `w` (since `bs[t'].1 = true` and `.2 > jfin.val`!)
    have hnot_in_w : z[p']'hp' ∉ w := by
      intro hmem
      have hside' : (bs[t']'ht').1 = true := by rw [← hside, hbt]; simp [hzp, expandSym]
      rw [hbt'] at hside' hj_lt
      cases hzp' : z[p']'hp' with
      | A =>
        simp only [hzp', expandSym, List.length_cons, List.length_nil] at hd'
        rcases (show d' = 0 ∨ d' = 1 by omega) with rfl | rfl <;> simp [hzp', expandSym] at hside'
      | alpha i =>
        simp only [hzp', expandSym, List.length_singleton] at hd'
        have : d' = 0 := by omega
        subst this; simp [hzp', expandSym] at hside'
      | B => exact hQlt.1 (by rw [hj_eq]; exact hzp' ▸ hmem)
      | beta i =>
        simp only [hzp', expandSym, List.length_singleton] at hd'
        have : d' = 0 := by omega
        subst this
        have hi_lt : i.val < j := hQlt.2 i (by rw [hj_eq]; exact hzp' ▸ hmem)
        simp [hzp', expandSym, j, hbt, hzp] at hj_lt
        omega
    have ht_eq0 : t = (expandWord k hk (z.take p)).length := by omega
    have hbp_t : blockPos r bs t = (piWord r (z.take p)).length := by rw [ht_eq0, hbp_exp]
    constructor
    · intro hlt_tt'
      have hp_lt_p' : p < p' := by
        by_contra hge
        have hle : (expandWord k hk (z.take p')).length ≤ (expandWord k hk (z.take p)).length := by
          have hsub : z.take p' <+: z.take p := by
            refine ⟨(z.take p).drop p', ?_⟩
            have : (z.take p).take p' = z.take p' := by rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩; rw [← hu, expandWord_append, List.length_append]; omega
        by_cases hpeq : p' = p
        · subst hpeq; simp only [hzp, expandSym, List.length_singleton] at hd'; omega
        · have hle2 : (expandWord k hk (z.take (p' + 1))).length ≤ (expandWord k hk (z.take p)).length := by
            have hsub : z.take (p' + 1) <+: z.take p := by
              refine ⟨(z.take p).drop (p' + 1), ?_⟩
              have : (z.take p).take (p' + 1) = z.take (p' + 1) := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [← this, List.take_append_drop]
            rcases hsub with ⟨u, hu⟩; rw [← hu, expandWord_append, List.length_append]; omega
          have hstep' : (expandWord k hk (z.take (p' + 1))).length =
              (expandWord k hk (z.take p')).length + (expandSym k hk (z[p']'hp')).length := by
            rw [List.take_succ_eq_append_getElem hp', expandWord_append, List.length_append]; simp [expandWord]
          omega
      have hp'_ge : p + 1 + w.length ≤ p' := by
        by_contra hlt_p'
        apply hnot_in_w
        have hidx : p' - (p + 1) < w.length := by omega
        have hgetw : w[p' - (p + 1)]'hidx = z[p']'hp' := by
          apply getElem_of_getElem?_eq_some
          rw [← hright, List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p + 1 + (p' - (p + 1)) = p' by omega, List.getElem?_eq_getElem hp']
        rw [← hgetw]; exact List.getElem_mem hidx
      have hbp_le : (piWord r (z.take (p + 1 + w.length))).length ≤ blockPos r bs t' := by
        rw [← hbp_exp (p + 1 + w.length)]
        have hle_exp : (expandWord k hk (z.take (p + 1 + w.length))).length ≤ t' := by
          have hsub : z.take (p + 1 + w.length) <+: z.take p' := by
            refine ⟨(z.take p').drop (p + 1 + w.length), ?_⟩
            have : (z.take p').take (p + 1 + w.length) = z.take (p + 1 + w.length) := by
              rw [List.take_take, Nat.min_eq_left hp'_ge]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        rcases eq_or_lt_of_le hle_exp with heq' | hlt'
        · rw [heq']
        · exact (blockPos_strictMono hr bs hlt' (by omega)).le
      have hsp : z.take (p + 1 + w.length) = z.take p ++ [z[p]'hp] ++ w := by
        calc z.take (p + 1 + w.length)
            = z.take (p + 1) ++ (z.drop (p + 1)).take w.length := List.take_add
          _ = z.take p ++ [z[p]'hp] ++ w := by rw [hright, List.take_succ_eq_append_getElem hp]
      have hlen_sp : (piWord r (z.take (p + 1 + w.length))).length =
          (piWord r (z.take p)).length + (piBlock r (z[p]'hp)).length + Lval r (k + j) := by
        rw [hsp, piWord_append, piWord_append, List.length_append, List.length_append,
            show piWord r [z[p]'hp] = piBlock r (z[p]'hp) by simp [piWord],
            hj_eq, piWord_sigmaIter_A_length]
      have hgoal1 : Lval r (k + j) ≤ blockPos r bs t' - blockPos r bs t := by omega
      exact hgoal1
    · intro hlt_t't
      have hp'_lt_p : p' < p := by
        by_contra hge
        have hle : (expandWord k hk (z.take p)).length ≤ (expandWord k hk (z.take p')).length := by
          have hsub : z.take p <+: z.take p' := by
            refine ⟨(z.take p').drop p, ?_⟩
            have : (z.take p').take p = z.take p := by rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        omega
      have hp'_lt : p' < p - w.length := by
        by_contra hge
        apply hnot_in_w
        have hidx : p' - (p - w.length) < w.length := by omega
        have hgetw : w[p' - (p - w.length)]'hidx = z[p']'hp' := by
          apply getElem_of_getElem?_eq_some
          have hg := congrArg (fun l => l[p' - (p - w.length)]?) hleft
          rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p - w.length + (p' - (p - w.length)) = p' by omega, List.getElem?_eq_getElem hp'] at hg
          exact hg.symm
        rw [← hgetw]; exact List.getElem_mem hidx
      have ht'_le : t' < (expandWord k hk (z.take (p - w.length))).length := by
        have hstep' : (expandWord k hk (z.take (p' + 1))).length =
            (expandWord k hk (z.take p')).length + (expandSym k hk (z[p']'hp')).length := by
          rw [List.take_succ_eq_append_getElem hp', expandWord_append, List.length_append]; simp [expandWord]
        have hle_exp : (expandWord k hk (z.take (p' + 1))).length ≤ (expandWord k hk (z.take (p - w.length))).length := by
          have hsub : z.take (p' + 1) <+: z.take (p - w.length) := by
            refine ⟨(z.take (p - w.length)).drop (p' + 1), ?_⟩
            have : (z.take (p - w.length)).take (p' + 1) = z.take (p' + 1) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        omega
      have hbp_lt : blockPos r bs t' < (piWord r (z.take (p - w.length))).length := by
        rw [← hbp_exp (p - w.length)]
        have hle_len : (expandWord k hk (z.take (p - w.length))).length ≤ bs.length := by
          have h := congrArg (fun l => (expandWord k hk l).length) (List.take_append_drop (p - w.length) z)
          rw [expandWord_append, List.length_append] at h; change _ ≤ (expandWord k hk z).length; omega
        exact blockPos_strictMono hr bs ht'_le hle_len
      have hsp : z.take p = z.take (p - w.length) ++ w := by
        calc z.take p = z.take (p - w.length + w.length) := by congr 1; omega
          _ = z.take (p - w.length) ++ (z.drop (p - w.length)).take w.length := List.take_add
          _ = z.take (p - w.length) ++ w := by rw [hleft]
      have hlen_sp : (piWord r (z.take p)).length =
          (piWord r (z.take (p - w.length))).length + Lval r (k + j) := by
        rw [hsp, piWord_append, List.length_append, hj_eq, piWord_sigmaIter_A_length]
      have hgoal2 : Lval r (k + j) ≤ blockPos r bs t - blockPos r bs t' := by omega
      exact hgoal2
  | alpha jfin =>
    simp only [hzp, expandSym, List.length_singleton] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hj_eq : j = jfin.val := by simp [j, hbt, hzp, expandSym]
    have hzp_get : z[p]? = some (.alpha jfin) := by rw [List.getElem?_eq_getElem hp, hzp]
    rcases hfl.2 p jfin hzp_get with ⟨hw_le, hleft, hright⟩
    set w := sigmaIter k hk jfin.val [.B]
    change (z.drop (p - w.length)).take w.length = w at hleft
    change (z.drop (p + 1)).take w.length = w at hright
    have hw_flip : w = (sigmaIter k hk jfin.val [.A]).map flipSym := by
      rw [← sigmaIter_map_flip]; rfl
    have hnot_in_w : z[p']'hp' ∉ w := by
      intro hmem
      rw [hw_flip, List.mem_map] at hmem
      rcases hmem with ⟨y, hy_mem, hy_eq⟩
      have hside' : (bs[t']'ht').1 = false := by rw [← hside, hbt]; simp [hzp, expandSym]
      rw [hbt'] at hside' hj_lt
      cases hzp' : z[p']'hp' with
      | B =>
        simp only [hzp', expandSym, List.length_cons, List.length_nil] at hd'
        rcases (show d' = 0 ∨ d' = 1 by omega) with rfl | rfl <;> simp [hzp', expandSym] at hside'
      | beta i =>
        simp only [hzp', expandSym, List.length_singleton] at hd'
        have : d' = 0 := by omega
        subst this; simp [hzp', expandSym] at hside'
      | A =>
        rw [hzp'] at hy_eq
        have hyB : y = .B := by cases y <;> simp [flipSym] at hy_eq; rfl
        exact hQlt.1 (by rw [hj_eq]; exact hyB ▸ hy_mem)
      | alpha i =>
        rw [hzp'] at hy_eq
        have hyb : y = .beta i := by
          cases y with
          | beta i' => simp [flipSym] at hy_eq; rw [hy_eq]
          | _ => simp [flipSym] at hy_eq
        simp only [hzp', expandSym, List.length_singleton] at hd'
        have : d' = 0 := by omega
        subst this
        have hi_lt : i.val < j := hQlt.2 i (by rw [hj_eq]; exact hyb ▸ hy_mem)
        simp [hzp', expandSym, j, hbt, hzp] at hj_lt
        omega
    have ht_eq0 : t = (expandWord k hk (z.take p)).length := by omega
    have hbp_t : blockPos r bs t = (piWord r (z.take p)).length := by rw [ht_eq0, hbp_exp]
    constructor
    · intro hlt_tt'
      have hp_lt_p' : p < p' := by
        by_contra hge
        by_cases hpeq : p' = p
        · subst hpeq; simp only [hzp, expandSym, List.length_singleton] at hd'; omega
        · have hle2 : (expandWord k hk (z.take (p' + 1))).length ≤ (expandWord k hk (z.take p)).length := by
            have hsub : z.take (p' + 1) <+: z.take p := by
              refine ⟨(z.take p).drop (p' + 1), ?_⟩
              have : (z.take p).take (p' + 1) = z.take (p' + 1) := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [← this, List.take_append_drop]
            rcases hsub with ⟨u, hu⟩; rw [← hu, expandWord_append, List.length_append]; omega
          have hstep' : (expandWord k hk (z.take (p' + 1))).length =
              (expandWord k hk (z.take p')).length + (expandSym k hk (z[p']'hp')).length := by
            rw [List.take_succ_eq_append_getElem hp', expandWord_append, List.length_append]; simp [expandWord]
          omega
      have hp'_ge : p + 1 + w.length ≤ p' := by
        by_contra hlt_p'
        apply hnot_in_w
        have hidx : p' - (p + 1) < w.length := by omega
        have hgetw : w[p' - (p + 1)]'hidx = z[p']'hp' := by
          apply getElem_of_getElem?_eq_some
          rw [← hright, List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p + 1 + (p' - (p + 1)) = p' by omega, List.getElem?_eq_getElem hp']
        rw [← hgetw]; exact List.getElem_mem hidx
      have hbp_le : (piWord r (z.take (p + 1 + w.length))).length ≤ blockPos r bs t' := by
        rw [← hbp_exp (p + 1 + w.length)]
        have hle_exp : (expandWord k hk (z.take (p + 1 + w.length))).length ≤ t' := by
          have hsub : z.take (p + 1 + w.length) <+: z.take p' := by
            refine ⟨(z.take p').drop (p + 1 + w.length), ?_⟩
            have : (z.take p').take (p + 1 + w.length) = z.take (p + 1 + w.length) := by
              rw [List.take_take, Nat.min_eq_left hp'_ge]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        rcases eq_or_lt_of_le hle_exp with heq' | hlt'
        · rw [heq']
        · exact (blockPos_strictMono hr bs hlt' (by omega)).le
      have hsp : z.take (p + 1 + w.length) = z.take p ++ [z[p]'hp] ++ w := by
        calc z.take (p + 1 + w.length)
            = z.take (p + 1) ++ (z.drop (p + 1)).take w.length := List.take_add
          _ = z.take p ++ [z[p]'hp] ++ w := by rw [hright, List.take_succ_eq_append_getElem hp]
      have hlen_sp : (piWord r (z.take (p + 1 + w.length))).length =
          (piWord r (z.take p)).length + (piBlock r (z[p]'hp)).length + Lval r (k + j) := by
        rw [hsp, piWord_append, piWord_append, List.length_append, List.length_append,
            show piWord r [z[p]'hp] = piBlock r (z[p]'hp) by simp [piWord],
            hj_eq, piWord_sigmaIter_B_length]
      have hgoal1 : Lval r (k + j) ≤ blockPos r bs t' - blockPos r bs t := by omega
      exact hgoal1
    · intro hlt_t't
      have hp'_lt_p : p' < p := by
        by_contra hge
        have hle : (expandWord k hk (z.take p)).length ≤ (expandWord k hk (z.take p')).length := by
          have hsub : z.take p <+: z.take p' := by
            refine ⟨(z.take p').drop p, ?_⟩
            have : (z.take p').take p = z.take p := by rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        omega
      have hp'_lt : p' < p - w.length := by
        by_contra hge
        apply hnot_in_w
        have hidx : p' - (p - w.length) < w.length := by omega
        have hgetw : w[p' - (p - w.length)]'hidx = z[p']'hp' := by
          apply getElem_of_getElem?_eq_some
          have hg := congrArg (fun l => l[p' - (p - w.length)]?) hleft
          rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p - w.length + (p' - (p - w.length)) = p' by omega, List.getElem?_eq_getElem hp'] at hg
          exact hg.symm
        rw [← hgetw]; exact List.getElem_mem hidx
      have ht'_le : t' < (expandWord k hk (z.take (p - w.length))).length := by
        have hstep' : (expandWord k hk (z.take (p' + 1))).length =
            (expandWord k hk (z.take p')).length + (expandSym k hk (z[p']'hp')).length := by
          rw [List.take_succ_eq_append_getElem hp', expandWord_append, List.length_append]; simp [expandWord]
        have hle_exp : (expandWord k hk (z.take (p' + 1))).length ≤ (expandWord k hk (z.take (p - w.length))).length := by
          have hsub : z.take (p' + 1) <+: z.take (p - w.length) := by
            refine ⟨(z.take (p - w.length)).drop (p' + 1), ?_⟩
            have : (z.take (p - w.length)).take (p' + 1) = z.take (p' + 1) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← this, List.take_append_drop]
          rcases hsub with ⟨u, hu⟩
          have hlen_u := congrArg (fun l => (expandWord k hk l).length) hu
          rw [expandWord_append, List.length_append] at hlen_u; omega
        omega
      have hbp_lt : blockPos r bs t' < (piWord r (z.take (p - w.length))).length := by
        rw [← hbp_exp (p - w.length)]
        have hle_len : (expandWord k hk (z.take (p - w.length))).length ≤ bs.length := by
          have h := congrArg (fun l => (expandWord k hk l).length) (List.take_append_drop (p - w.length) z)
          rw [expandWord_append, List.length_append] at h; change _ ≤ (expandWord k hk z).length; omega
        exact blockPos_strictMono hr bs ht'_le hle_len
      have hsp : z.take p = z.take (p - w.length) ++ w := by
        calc z.take p = z.take (p - w.length + w.length) := by congr 1; omega
          _ = z.take (p - w.length) ++ (z.drop (p - w.length)).take w.length := List.take_add
          _ = z.take (p - w.length) ++ w := by rw [hleft]
      have hlen_sp : (piWord r (z.take p)).length =
          (piWord r (z.take (p - w.length))).length + Lval r (k + j) := by
        rw [hsp, piWord_append, List.length_append, hj_eq, piWord_sigmaIter_B_length]
      have hgoal2 : Lval r (k + j) ≤ blockPos r bs t - blockPos r bs t' := by omega
      exact hgoal2

/-- **Lemma 7.5 (Case 2A non-square):** If three blocks `b₁, b₂, b₃` at positions `s - 1, s + q - 1, s + 2q - 1`
    in `bs = expandWord (2r+1) _ (sigmaIter (2r+1) _ T [.A])` have the same side `.1`, with
    `b₁ ≠ b₂` and `b₂ ≠ b₃`, and `O = l_L + l_R - |bw₂|` satisfies `l_L ≤ min |bw₁| |bw₂| + 1` and
    `l_R ≤ min |bw₂| |bw₃| + 1`, then `((R r).length + 1) * O ≤ p` where
    `p = blockPos r bs (s + q) - blockPos r bs s = blockPos r bs (s + 2q - 1) - blockPos r bs (s + q - 1)`. -/
lemma F_avoidsExpGt_case2A_nonsq {r T s q O l_L l_R p : ℕ} (hr : 2 ≤ r)
    (hs1 : 1 ≤ s) (hq2 : 2 ≤ q)
    (hbound : s + 2 * q - 1 < (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (hp1 : p = blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q - 1) -
               blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s - 1) ∨
           blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q - 1) -
               blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s - 1) ≤ p + 2 * (R r).length + 3)
    (hp_eq1 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q) =
              blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) s + p)
    (hp_eq2 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + 2 * q - 1) =
              blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q - 1) + p)
    (hside12 : ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s - 1]'(by omega)).1 =
               ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega)).1)
    (hside23 : ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega)).1 =
               ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + 2 * q - 1]'hbound).1)
    (hne12 : (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s - 1]'(by omega) ≠
             (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega))
    (hne23 : (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega) ≠
             (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + 2 * q - 1]'hbound)
    (hlL1 : l_L ≤ (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s - 1]'(by omega))).length + 1)
    (hlL2 : l_L ≤ (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega))).length + 1)
    (hlR2 : l_R ≤ (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega))).length + 1)
    (hlR3 : l_R ≤ (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + 2 * q - 1]'hbound)).length + 1)
    (hO : O + (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega))).length = l_L + l_R) :
    ((R r).length + 1) * O ≤ p := by
  set k := 2 * r + 1
  set bs := expandWord k (by omega) (sigmaIter k (by omega) T [.A])
  set b₁ := bs[s - 1]'(by omega)
  set b₂ := bs[s + q - 1]'(by omega)
  set b₃ := bs[s + 2 * q - 1]'hbound
  have hbw_len : ∀ b : ElemBlock k, (blockWord r b).length + 2 = Lval r b.2.val := by
    intro b
    unfold Lval blockWord
    rw [M_lt_k b.2.isLt]
    cases b.1 <;> simp
  have hne12_val : b₁.2.val ≠ b₂.2.val := by
    intro heq'; apply hne12; exact Prod.ext hside12 (Fin.ext heq')
  have hne23_val : b₂.2.val ≠ b₃.2.val := by
    intro heq'; apply hne23; exact Prod.ext hside23 (Fin.ext heq')
  have harith : ∀ j, j < 2 * r → O ≤ Lval r j → Lval r (k + j) ≤ p → ((R r).length + 1) * O ≤ p := by
    intro j hj hO_le hp_ge
    have hL1 := Lval_le_three_mul_pow hr (show j ≤ 2 * r + 1 by omega)
    have hL2 := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) j
    rw [Lval_k] at hL2
    have h1 : ((R r).length + 1) * Lval r j ≤ ((R r).length + 1) * (3 * 2 ^ j) :=
      Nat.mul_le_mul_left _ hL1
    have h2 : ((R r).length + 1) * (3 * 2 ^ j) ≤ 2 ^ j * (4 * (R r).length + 6) := by
      have : 3 * ((R r).length + 1) ≤ 4 * (R r).length + 6 := by omega
      calc ((R r).length + 1) * (3 * 2 ^ j)
          = 2 ^ j * (3 * ((R r).length + 1)) := by ring
        _ ≤ 2 ^ j * (4 * (R r).length + 6) := Nat.mul_le_mul_left _ this
    have h3 : ((R r).length + 1) * O ≤ ((R r).length + 1) * Lval r j :=
      Nat.mul_le_mul_left _ hO_le
    dsimp only [k] at hp_ge; omega
  -- Check which of `b₁.2.val, b₂.2.val, b₃.2.val` is minimal!
  by_cases h2_min : b₂.2.val < b₁.2.val ∧ b₂.2.val < b₃.2.val
  · have hdist := (flanking_block_dist_ge hr (t := s + q - 1) (t' := s + 2 * q - 1) (by omega) hbound hside23 h2_min.2).1 (by omega)
    have hO_le : O ≤ Lval r b₂.2.val := by have := hbw_len b₂; omega
    exact harith b₂.2.val (by have := b₁.2.isLt; omega) hO_le (by dsimp only [k, bs, b₂] at hdist hp_eq2 ⊢; omega)
  · by_cases h1_lt_2 : b₁.2.val < b₂.2.val
    · have hdist := (flanking_block_dist_ge hr (t := s - 1) (t' := s + q - 1) (by omega) (by omega) hside12 h1_lt_2).1 (by omega)
      have hsucc1 := blockPos_succ r (bs := bs) (t := s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at hsucc1
      have hsucc2 := blockPos_succ r (bs := bs) (t := s + q - 1) (by omega)
      rw [show s + q - 1 + 1 = s + q by omega] at hsucc2
      have hlen_lt : (blockWord r b₁).length < (blockWord r b₂).length := by
        unfold blockWord
        have := Pext_length_strictMono hr h1_lt_2 b₂.2.isLt
        cases hb1 : b₁.1 <;> cases hb2 : b₂.1 <;> simp [hb1, hb2] at hside12 ⊢ <;> exact this
      have hO_le : O ≤ Lval r b₁.2.val := by have := hbw_len b₁; omega
      exact harith b₁.2.val (by have := b₂.2.isLt; omega) hO_le (by dsimp only [k, bs, b₁, b₂] at hdist hsucc1 hsucc2 hp_eq1 hlen_lt ⊢; omega)
    · have h3_lt_2 : b₃.2.val < b₂.2.val := by omega
      have hdist := (flanking_block_dist_ge hr (t := s + 2 * q - 1) (t' := s + q - 1) hbound (by omega) hside23.symm h3_lt_2).2 (by omega)
      have hO_le : O ≤ Lval r b₃.2.val := by have := hbw_len b₃; omega
      exact harith b₃.2.val (by have := b₂.2.isLt; omega) hO_le (by dsimp only [k, bs, b₃] at hdist hp_eq2 ⊢; omega)


/-! ### Lemma 2: Orbit-Free Symbolic Square Descent in `σ_k^T(A)` -/

/-- In any `ValidZ` word, no two adjacent symbols are equal (`q_z ≥ 2` for any square). -/
lemma validZ_no_adj_eq {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z)
    {i : ℕ} (hi : i + 1 < z.length) : z[i]'(by omega) ≠ z[i + 1]'hi := by
  intro heq
  cases hx : z[i]'(by omega) with
  | A =>
    exact hz.no_AA i ⟨by rw [List.getElem?_eq_getElem (by omega), hx],
                      by rw [List.getElem?_eq_getElem hi, ← heq, hx]⟩
  | B =>
    exact hz.no_BB i ⟨by rw [List.getElem?_eq_getElem (by omega), hx],
                      by rw [List.getElem?_eq_getElem hi, ← heq, hx]⟩
  | beta j =>
    have hfl := (hz.beta_flank i j (by rw [List.getElem?_eq_getElem (by omega), hx])).2.2
    rw [List.getElem?_eq_getElem hi, ← heq, hx] at hfl; simp at hfl
  | alpha j =>
    have hfl := (hz.alpha_flank i j (by rw [List.getElem?_eq_getElem (by omega), hx])).2.2
    rw [List.getElem?_eq_getElem hi, ← heq, hx] at hfl; simp at hfl

/-- Every 4 consecutive positions of `sigmaList k hk z` (`ValidZ z`) contain a `beta 0` or `alpha 0`. -/
lemma sigmaList_four_has_zero {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z)
    {i : ℕ} (hi : i + 3 < (sigmaList k hk z).length) :
    ∃ j, i ≤ j ∧ j ≤ i + 3 ∧
      ((sigmaList k hk z)[j]? = some (.beta ⟨0, hk⟩) ∨
       (sigmaList k hk z)[j]? = some (.alpha ⟨0, hk⟩)) := by
  have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (sigma k hk (z[p]'hp)).length),
      (sigmaList k hk z)[symPos k hk z p + d]? = some ((sigma k hk (z[p]'hp))[d]'hd) :=
    fun p hp d hd => flatMap_getElem?_at (sigma k hk) z hp hd
  rcases sigmaList_locate k hk z (show i < (sigmaList k hk z).length by omega) with
    ⟨p, hp, d, hd, rfl, _⟩
  have hAB_mid : ∀ (p' : ℕ) (hp' : p' < z.length), z[p']'hp' = .A ∨ z[p']'hp' = .B →
      (sigmaList k hk z)[symPos k hk z p' + 1]? = some (.beta ⟨0, hk⟩) ∨
      (sigmaList k hk z)[symPos k hk z p' + 1]? = some (.alpha ⟨0, hk⟩) := by
    intro p' hp' hAB
    rcases hAB with hA | hB
    · left; simpa [hA, sigma] using hget_at p' hp' 1 (by rw [hA]; simp [sigma])
    · right; simpa [hB, sigma] using hget_at p' hp' 1 (by rw [hB]; simp [sigma])
  cases hzp : z[p]'hp with
  | A =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · exact ⟨symPos k hk z p + 1, by omega, by omega, hAB_mid p hp (Or.inl hzp)⟩
    · exact ⟨symPos k hk z p + 1, by omega, by omega, hAB_mid p hp (Or.inl hzp)⟩
    · have hp1 : p + 1 < z.length := by
        by_contra hge
        have hstep := symPos_succ k hk hp; rw [hzp] at hstep; simp [sigma] at hstep
        have hlast : symPos k hk z (p + 1) = (sigmaList k hk z).length := by
          unfold symPos; rw [List.take_of_length_le (by omega)]
        omega
      have hpos1 : symPos k hk z (p + 1) = symPos k hk z p + 3 := by
        rw [symPos_succ k hk hp, hzp]; simp [sigma]
      cases hzp1 : z[p + 1]'hp1 with
      | A => exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inl hzp1)⟩
      | B => exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inr hzp1)⟩
      | beta j =>
        have hfl := (hz.beta_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.2
        have hp2 : p + 2 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzp2 : z[p + 2]'hp2 = .A := getElem_of_getElem?_eq_some hp2 hfl
        have hpos2 : symPos k hk z (p + 2) = symPos k hk z p + 4 := by
          have := symPos_succ k hk hp1; rw [show p + 1 + 1 = p + 2 by omega, hzp1] at this; simp only [sigma] at this
          by_cases hlt : j.val + 1 < k
          · rw [dif_pos hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
          · rw [dif_neg hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
        exact ⟨symPos k hk z (p + 2) + 1, by omega, by omega, hAB_mid (p + 2) hp2 (Or.inl hzp2)⟩
      | alpha j =>
        have hfl := (hz.alpha_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.2
        have hp2 : p + 2 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzp2 : z[p + 2]'hp2 = .B := getElem_of_getElem?_eq_some hp2 hfl
        have hpos2 : symPos k hk z (p + 2) = symPos k hk z p + 4 := by
          have := symPos_succ k hk hp1; rw [show p + 1 + 1 = p + 2 by omega, hzp1] at this; simp only [sigma] at this
          by_cases hlt : j.val + 1 < k
          · rw [dif_pos hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
          · rw [dif_neg hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
        exact ⟨symPos k hk z (p + 2) + 1, by omega, by omega, hAB_mid (p + 2) hp2 (Or.inr hzp2)⟩
  | B =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · exact ⟨symPos k hk z p + 1, by omega, by omega, hAB_mid p hp (Or.inr hzp)⟩
    · exact ⟨symPos k hk z p + 1, by omega, by omega, hAB_mid p hp (Or.inr hzp)⟩
    · have hp1 : p + 1 < z.length := by
        by_contra hge
        have hstep := symPos_succ k hk hp; rw [hzp] at hstep; simp [sigma] at hstep
        have hlast : symPos k hk z (p + 1) = (sigmaList k hk z).length := by
          unfold symPos; rw [List.take_of_length_le (by omega)]
        omega
      have hpos1 : symPos k hk z (p + 1) = symPos k hk z p + 3 := by
        rw [symPos_succ k hk hp, hzp]; simp [sigma]
      cases hzp1 : z[p + 1]'hp1 with
      | A => exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inl hzp1)⟩
      | B => exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inr hzp1)⟩
      | beta j =>
        have hfl := (hz.beta_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.2
        have hp2 : p + 2 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzp2 : z[p + 2]'hp2 = .A := getElem_of_getElem?_eq_some hp2 hfl
        have hpos2 : symPos k hk z (p + 2) = symPos k hk z p + 4 := by
          have := symPos_succ k hk hp1; rw [show p + 1 + 1 = p + 2 by omega, hzp1] at this; simp only [sigma] at this
          by_cases hlt : j.val + 1 < k
          · rw [dif_pos hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
          · rw [dif_neg hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
        exact ⟨symPos k hk z (p + 2) + 1, by omega, by omega, hAB_mid (p + 2) hp2 (Or.inl hzp2)⟩
      | alpha j =>
        have hfl := (hz.alpha_flank (p + 1) j (by rw [List.getElem?_eq_getElem hp1, hzp1])).2.2
        have hp2 : p + 2 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzp2 : z[p + 2]'hp2 = .B := getElem_of_getElem?_eq_some hp2 hfl
        have hpos2 : symPos k hk z (p + 2) = symPos k hk z p + 4 := by
          have := symPos_succ k hk hp1; rw [show p + 1 + 1 = p + 2 by omega, hzp1] at this; simp only [sigma] at this
          by_cases hlt : j.val + 1 < k
          · rw [dif_pos hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
          · rw [dif_neg hlt] at this; simp only [List.length_cons, List.length_nil] at this; omega
        exact ⟨symPos k hk z (p + 2) + 1, by omega, by omega, hAB_mid (p + 2) hp2 (Or.inr hzp2)⟩
  | beta j =>
    have hd0 : d = 0 := by simp only [hzp, sigma] at hd; split_ifs at hd <;> simp at hd <;> omega
    subst hd0
    have hfl := (hz.beta_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
    have hp1 : p + 1 < z.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
    have hzp1 : z[p + 1]'hp1 = .A := getElem_of_getElem?_eq_some hp1 hfl
    have hpos1 : symPos k hk z (p + 1) = symPos k hk z p + 1 := by
      have := symPos_succ k hk hp; rw [hzp] at this; simp only [sigma] at this
      split_ifs at this <;> simp at this <;> omega
    exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inl hzp1)⟩
  | alpha j =>
    have hd0 : d = 0 := by simp only [hzp, sigma] at hd; split_ifs at hd <;> simp at hd <;> omega
    subst hd0
    have hfl := (hz.alpha_flank p j (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
    have hp1 : p + 1 < z.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
    have hzp1 : z[p + 1]'hp1 = .B := getElem_of_getElem?_eq_some hp1 hfl
    have hpos1 : symPos k hk z (p + 1) = symPos k hk z p + 1 := by
      have := symPos_succ k hk hp; rw [hzp] at this; simp only [sigma] at this
      split_ifs at this <;> simp at this <;> omega
    exact ⟨symPos k hk z (p + 1) + 1, by omega, by omega, hAB_mid (p + 1) hp1 (Or.inr hzp1)⟩

/-- Helper: cyclic rotation invariance of `flatMap` length. -/
lemma flatMap_length_of_periodic_shift {α β : Type*} (f : α → List β) {z : List α}
    {a b q : ℕ} (ha : a + q ≤ z.length) (hb : b + q ≤ z.length)
    (hper : ∀ i, min a b ≤ i → i < max a b → z[i]? = z[i + q]?) :
    (((z.drop a).take q).flatMap f).length = (((z.drop b).take q).flatMap f).length := by
  suffices ∀ x y, x ≤ y → y + q ≤ z.length →
      (∀ i, x ≤ i → i < y → z[i]? = z[i + q]?) →
      (((z.drop x).take q).flatMap f).length = (((z.drop y).take q).flatMap f).length by
    rcases le_total a b with hab | hba
    · exact this a b hab hb (fun i h1 h2 => hper i (by omega) (by omega))
    · exact (this b a hba ha (fun i h1 h2 => hper i (by omega) (by omega))).symm
  intro x y hxy hy hstep
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  clear hxy
  induction d with
  | zero => simp
  | succ m ih =>
    have hm := ih (by omega) (fun i h1 h2 => hstep i h1 (by omega))
    rw [hm]
    have hlt1 : x + m < z.length := by omega
    have hlt2 : x + m + q < z.length := by omega
    have heq_xy : z[x + m]'hlt1 = z[x + m + q]'hlt2 := by
      have := hstep (x + m) (by omega) (by omega)
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at this
      exact Option.some.inj this
    have hslice1 : (z.drop (x + m)).take (q + 1) = z[x + m]'hlt1 :: (z.drop (x + (m + 1))).take q := by
      rw [List.drop_eq_getElem_cons hlt1, List.take_succ_cons, show x + (m + 1) = x + m + 1 by omega]
    have hslice2 : (z.drop (x + m)).take (q + 1) = (z.drop (x + m)).take q ++ [z[x + m + q]'hlt2] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
    have hlen1 := congrArg (fun l => (l.flatMap f).length) (hslice1.symm.trans hslice2)
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.length_append, heq_xy] at hlen1
    omega

/-- Helper: characterizing when two distinct `Sym k` symbols share the first/last symbol of `σ_k`. -/
lemma sigma_first_last_eq_iff {k : ℕ} {hk : 1 ≤ k} {x y : Sym k} (hne : x ≠ y) :
    ((sigma k hk x)[0]'(sigma_length_pos k hk x) = (sigma k hk y)[0]'(sigma_length_pos k hk y) ↔
      (x = .A ∧ y = .alpha ⟨k - 1, by omega⟩) ∨ (x = .alpha ⟨k - 1, by omega⟩ ∧ y = .A) ∨
      (x = .B ∧ y = .beta ⟨k - 1, by omega⟩) ∨ (x = .beta ⟨k - 1, by omega⟩ ∧ y = .B)) ∧
    ((sigma k hk x)[(sigma k hk x).length - 1]'(by have := sigma_length_pos k hk x; omega) =
     (sigma k hk y)[(sigma k hk y).length - 1]'(by have := sigma_length_pos k hk y; omega) ↔
      (x = .A ∧ y = .alpha ⟨k - 1, by omega⟩) ∨ (x = .alpha ⟨k - 1, by omega⟩ ∧ y = .A) ∨
      (x = .B ∧ y = .beta ⟨k - 1, by omega⟩) ∨ (x = .beta ⟨k - 1, by omega⟩ ∧ y = .B)) := by
  have hfirst_eq_last : ∀ s : Sym k,
      (sigma k hk s)[(sigma k hk s).length - 1]'(by have := sigma_length_pos k hk s; omega) =
        (sigma k hk s)[0]'(sigma_length_pos k hk s) := by
    intro s
    cases s with
    | A => rfl
    | B => rfl
    | beta j => simp only [sigma]; split_ifs <;> rfl
    | alpha j => simp only [sigma]; split_ifs <;> rfl
  have h1 : (sigma k hk x)[0]'(sigma_length_pos k hk x) = (sigma k hk y)[0]'(sigma_length_pos k hk y) ↔
      (x = .A ∧ y = .alpha ⟨k - 1, by omega⟩) ∨ (x = .alpha ⟨k - 1, by omega⟩ ∧ y = .A) ∨
      (x = .B ∧ y = .beta ⟨k - 1, by omega⟩) ∨ (x = .beta ⟨k - 1, by omega⟩ ∧ y = .B) := by
    constructor
    · intro h
      cases x with
      | A =>
        cases y with
        | A => exact absurd rfl hne
        | B => simp [sigma] at h
        | beta j => simp [sigma] at h; split_ifs at h <;> simp at h
        | alpha j =>
          simp [sigma] at h
          split_ifs at h with hlt
          · simp at h
          · left; refine ⟨rfl, ?_⟩; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
      | B =>
        cases y with
        | B => exact absurd rfl hne
        | A => simp [sigma] at h
        | alpha j => simp [sigma] at h; split_ifs at h <;> simp at h
        | beta j =>
          simp [sigma] at h
          split_ifs at h with hlt
          · simp at h
          · right; right; left; refine ⟨rfl, ?_⟩; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
      | alpha j =>
        cases y with
        | A =>
          simp [sigma] at h
          split_ifs at h with hlt
          · simp at h
          · right; left; refine ⟨?_, rfl⟩; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
        | B => simp [sigma] at h; split_ifs at h <;> simp at h
        | beta j' =>
          simp only [sigma] at h
          by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at h
        | alpha j' =>
          simp only [sigma] at h
          by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at h
          · exact absurd (by congr 1; apply Fin.ext; omega) hne
          · exact absurd (by congr 1; apply Fin.ext; omega) hne
      | beta j =>
        cases y with
        | B =>
          simp [sigma] at h
          split_ifs at h with hlt
          · simp at h
          · right; right; right; refine ⟨?_, rfl⟩; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
        | A => simp [sigma] at h; split_ifs at h <;> simp at h
        | alpha j' =>
          simp only [sigma] at h
          by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at h
        | beta j' =>
          simp only [sigma] at h
          by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at h
          · exact absurd (by congr 1; apply Fin.ext; omega) hne
          · exact absurd (by congr 1; apply Fin.ext; omega) hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
  exact ⟨h1, by rw [hfirst_eq_last x, hfirst_eq_last y]; exact h1⟩

/-- Helper: in `sigmaList k hk z` (`ValidZ z`), if `z[a] ≠ z[b]` then at most 1 symbol matches
    at the start or end of their `σ_k`-images. -/
lemma sigmaList_mismatch_bounds {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z)
    {a b : ℕ} (ha : a < z.length) (hb : b < z.length) (hne : z[a]'ha ≠ z[b]'hb) :
    ((sigmaList k hk z)[symPos k hk z a]? ≠ (sigmaList k hk z)[symPos k hk z b]? ∨
     (sigmaList k hk z)[symPos k hk z a + 1]? ≠ (sigmaList k hk z)[symPos k hk z b + 1]?) ∧
    ((sigmaList k hk z)[symPos k hk z (a + 1) - 1]? ≠ (sigmaList k hk z)[symPos k hk z (b + 1) - 1]? ∨
     symPos k hk z (a + 1) < 2 ∨ symPos k hk z (b + 1) < 2 ∨
     (sigmaList k hk z)[symPos k hk z (a + 1) - 2]? ≠ (sigmaList k hk z)[symPos k hk z (b + 1) - 2]?) := by
  have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (sigma k hk (z[p]'hp)).length),
      (sigmaList k hk z)[symPos k hk z p + d]? = some ((sigma k hk (z[p]'hp))[d]'hd) :=
    fun p hp d hd => flatMap_getElem?_at (sigma k hk) z hp hd
  have hpair := sigma_first_last_eq_iff (hk := hk) hne
  constructor
  · by_cases hf : (sigma k hk (z[a]'ha))[0]'(sigma_length_pos k hk _) =
        (sigma k hk (z[b]'hb))[0]'(sigma_length_pos k hk _)
    · right
      have hcases := hpair.1.mp hf
      have hcheck_A_al : ∀ (p q : ℕ) (hp : p < z.length) (hq : q < z.length),
          z[p]'hp = .A → z[q]'hq = .alpha ⟨k - 1, by omega⟩ →
          (sigmaList k hk z)[symPos k hk z p + 1]? ≠ (sigmaList k hk z)[symPos k hk z q + 1]? := by
        intro p q hp hq hA hal
        have h1 := hget_at p hp 1 (by rw [hA]; simp [sigma])
        have hfl := (hz.alpha_flank q ⟨k - 1, by omega⟩ (by rw [List.getElem?_eq_getElem hq, hal])).2.2
        have hq1 : q + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzq1 : z[q + 1]'hq1 = .B := getElem_of_getElem?_eq_some hq1 hfl
        have hstep : symPos k hk z (q + 1) = symPos k hk z q + 1 := by
          rw [symPos_succ k hk hq, hal]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
        have h2 := hget_at (q + 1) hq1 0 (by rw [hzq1]; simp [sigma])
        rw [Nat.add_zero, hstep] at h2
        rw [h1, h2]; simp [hA, hzq1, sigma]
      have hcheck_B_be : ∀ (p q : ℕ) (hp : p < z.length) (hq : q < z.length),
          z[p]'hp = .B → z[q]'hq = .beta ⟨k - 1, by omega⟩ →
          (sigmaList k hk z)[symPos k hk z p + 1]? ≠ (sigmaList k hk z)[symPos k hk z q + 1]? := by
        intro p q hp hq hB hbe
        have h1 := hget_at p hp 1 (by rw [hB]; simp [sigma])
        have hfl := (hz.beta_flank q ⟨k - 1, by omega⟩ (by rw [List.getElem?_eq_getElem hq, hbe])).2.2
        have hq1 : q + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hzq1 : z[q + 1]'hq1 = .A := getElem_of_getElem?_eq_some hq1 hfl
        have hstep : symPos k hk z (q + 1) = symPos k hk z q + 1 := by
          rw [symPos_succ k hk hq, hbe]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
        have h2 := hget_at (q + 1) hq1 0 (by rw [hzq1]; simp [sigma])
        rw [Nat.add_zero, hstep] at h2
        rw [h1, h2]; simp [hB, hzq1, sigma]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcheck_A_al a b ha hb h1 h2
      · exact (hcheck_A_al b a hb ha h2 h1).symm
      · exact hcheck_B_be a b ha hb h1 h2
      · exact (hcheck_B_be b a hb ha h2 h1).symm
    · left
      have h1 := hget_at a ha 0 (sigma_length_pos k hk _)
      have h2 := hget_at b hb 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero] at h1 h2
      rw [h1, h2]; intro heq; exact hf (Option.some.inj heq)
  · by_cases hl : (sigma k hk (z[a]'ha))[(sigma k hk (z[a]'ha)).length - 1]'(by have := sigma_length_pos k hk (z[a]'ha); omega) =
        (sigma k hk (z[b]'hb))[(sigma k hk (z[b]'hb)).length - 1]'(by have := sigma_length_pos k hk (z[b]'hb); omega)
    · right; right; right
      have hcases := hpair.2.mp hl
      have hcheck_A_al : ∀ (p q : ℕ) (hp : p < z.length) (hq : q < z.length),
          z[p]'hp = .A → z[q]'hq = .alpha ⟨k - 1, by omega⟩ →
          (sigmaList k hk z)[symPos k hk z (p + 1) - 2]? ≠ (sigmaList k hk z)[symPos k hk z (q + 1) - 2]? := by
        intro p q hp hq hA hal
        have hstep_p : symPos k hk z (p + 1) = symPos k hk z p + 3 := by
          rw [symPos_succ k hk hp, hA]; simp [sigma]
        have h1 := hget_at p hp 1 (by rw [hA]; simp [sigma])
        have hfl := hz.alpha_flank q ⟨k - 1, by omega⟩ (by rw [List.getElem?_eq_getElem hq, hal])
        have hq0 : 0 < q := hfl.1
        have hzq1 : z[q - 1]'(by omega) = .B := getElem_of_getElem?_eq_some (by omega) hfl.2.1
        have hstep_q1 : symPos k hk z q = symPos k hk z (q - 1) + 3 := by
          have := symPos_succ k hk (z := z) (t := q - 1) (by omega)
          rw [show q - 1 + 1 = q by omega, hzq1] at this; simp [sigma] at this; exact this
        have hstep_q2 : symPos k hk z (q + 1) = symPos k hk z q + 1 := by
          rw [symPos_succ k hk hq, hal]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
        have h2 := hget_at (q - 1) (by omega) 2 (by rw [hzq1]; simp [sigma])
        rw [show symPos k hk z (p + 1) - 2 = symPos k hk z p + 1 by omega,
            show symPos k hk z (q + 1) - 2 = symPos k hk z (q - 1) + 2 by omega, h1, h2]
        simp [hA, hzq1, sigma]
      have hcheck_B_be : ∀ (p q : ℕ) (hp : p < z.length) (hq : q < z.length),
          z[p]'hp = .B → z[q]'hq = .beta ⟨k - 1, by omega⟩ →
          (sigmaList k hk z)[symPos k hk z (p + 1) - 2]? ≠ (sigmaList k hk z)[symPos k hk z (q + 1) - 2]? := by
        intro p q hp hq hB hbe
        have hstep_p : symPos k hk z (p + 1) = symPos k hk z p + 3 := by
          rw [symPos_succ k hk hp, hB]; simp [sigma]
        have h1 := hget_at p hp 1 (by rw [hB]; simp [sigma])
        have hfl := hz.beta_flank q ⟨k - 1, by omega⟩ (by rw [List.getElem?_eq_getElem hq, hbe])
        have hq0 : 0 < q := hfl.1
        have hzq1 : z[q - 1]'(by omega) = .A := getElem_of_getElem?_eq_some (by omega) hfl.2.1
        have hstep_q1 : symPos k hk z q = symPos k hk z (q - 1) + 3 := by
          have := symPos_succ k hk (z := z) (t := q - 1) (by omega)
          rw [show q - 1 + 1 = q by omega, hzq1] at this; simp [sigma] at this; exact this
        have hstep_q2 : symPos k hk z (q + 1) = symPos k hk z q + 1 := by
          rw [symPos_succ k hk hq, hbe]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
        have h2 := hget_at (q - 1) (by omega) 2 (by rw [hzq1]; simp [sigma])
        rw [show symPos k hk z (p + 1) - 2 = symPos k hk z p + 1 by omega,
            show symPos k hk z (q + 1) - 2 = symPos k hk z (q - 1) + 2 by omega, h1, h2]
        simp [hB, hzq1, sigma]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcheck_A_al a b ha hb h1 h2
      · exact (hcheck_A_al b a hb ha h2 h1).symm
      · exact hcheck_B_be a b ha hb h1 h2
      · exact (hcheck_B_be b a hb ha h2 h1).symm
    · left
      have h1 := hget_at a ha ((sigma k hk (z[a]'ha)).length - 1) (by have := sigma_length_pos k hk (z[a]'ha); omega)
      have h2 := hget_at b hb ((sigma k hk (z[b]'hb)).length - 1) (by have := sigma_length_pos k hk (z[b]'hb); omega)
      have hsa := symPos_succ k hk ha
      have hsb := symPos_succ k hk hb
      have hposa := sigma_length_pos k hk (z[a]'ha)
      have hposb := sigma_length_pos k hk (z[b]'hb)
      rw [show symPos k hk z (a + 1) - 1 = symPos k hk z a + ((sigma k hk (z[a]'ha)).length - 1) by omega,
          show symPos k hk z (b + 1) - 1 = symPos k hk z b + ((sigma k hk (z[b]'hb)).length - 1) by omega,
          h1, h2]
      intro heq; exact hl (Option.some.inj heq)

/-- Helper: first and last symbols of `sigmaIter k hk n [.A]` and `sigmaIter k hk n [.B]`. -/
lemma sigmaIter_A_first_last (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    0 < (sigmaIter k hk n [.A]).length ∧
    (sigmaIter k hk n [.A])[0]? = some .A ∧
    (sigmaIter k hk n [.A])[(sigmaIter k hk n [.A]).length - 1]? = some .A := by
  induction n with
  | zero => simp [sigmaIter]
  | succ m ih =>
    rcases ih with ⟨hpos, hf, hl⟩
    have hcons : sigmaIter k hk m [.A] = .A :: (sigmaIter k hk m [.A]).drop 1 := by
      have h0 : (sigmaIter k hk m [.A])[0]'hpos = .A := getElem_of_getElem?_eq_some hpos hf
      have hc := List.drop_eq_getElem_cons hpos
      rw [List.drop_zero, h0] at hc
      exact hc
    have hlast : sigmaIter k hk m [.A] = (sigmaIter k hk m [.A]).dropLast ++ [.A] := by
      have h1 : (sigmaIter k hk m [.A])[(sigmaIter k hk m [.A]).length - 1]'(by omega) = .A :=
        getElem_of_getElem?_eq_some (by omega) hl
      have hl' := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
      rw [List.getLast_eq_getElem, h1] at hl'
      exact hl'.symm
    refine ⟨?_, ?_, ?_⟩
    · change 0 < (sigmaList k hk (sigmaIter k hk m [.A])).length
      rw [hcons]; simp [sigmaList, sigma]
    · change (sigmaList k hk (sigmaIter k hk m [.A]))[0]? = some .A
      rw [hcons]; simp [sigmaList, sigma]
    · change (sigmaList k hk (sigmaIter k hk m [.A]))[(sigmaList k hk (sigmaIter k hk m [.A])).length - 1]? = some .A
      rw [hlast, sigmaList_append]
      have hsA : sigmaList k hk [.A] = [.A, .beta ⟨0, hk⟩, .A] := rfl
      rw [hsA, List.length_append, List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      rw [show (sigmaList k hk (sigmaIter k hk m [.A]).dropLast).length + 3 - 1 -
          (sigmaList k hk (sigmaIter k hk m [.A]).dropLast).length = 2 by omega]
      rfl

lemma sigmaIter_B_first_last (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    0 < (sigmaIter k hk n [.B]).length ∧
    (sigmaIter k hk n [.B])[0]? = some .B ∧
    (sigmaIter k hk n [.B])[(sigmaIter k hk n [.B]).length - 1]? = some .B := by
  have hB : sigmaIter k hk n [.B] = (sigmaIter k hk n [.A]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rcases sigmaIter_A_first_last k hk n with ⟨hpos, hf, hl⟩
  rw [hB, List.length_map, List.getElem?_map, List.getElem?_map, hf, hl]
  exact ⟨hpos, rfl, rfl⟩

/-- Left/right boundary flank predicate for a base overlap `W₀ B W₀` inside `z_base`. -/
def LeftFlankOK (k : ℕ) (hk : 1 ≤ k) (z_base : List (Sym k)) (s_start : ℕ) : Prop :=
  s_start = 0 ∨
  (3 ≤ s_start ∧ z_base[s_start - 3]? = some .B ∧
    z_base[s_start - 2]? = some (.alpha ⟨0, hk⟩) ∧ z_base[s_start - 1]? = some .B) ∨
  (∃ i : Fin k, 2 ≤ s_start ∧ z_base[s_start - 2]? = some .A ∧ z_base[s_start - 1]? = some (.beta i))

def RightFlankOK (k : ℕ) (hk : 1 ≤ k) (z_base : List (Sym k)) (e_end : ℕ) : Prop :=
  e_end = z_base.length ∨
  (e_end + 2 < z_base.length ∧ z_base[e_end]? = some .B ∧
    z_base[e_end + 1]? = some (.alpha ⟨0, hk⟩) ∧ z_base[e_end + 2]? = some .B) ∨
  (∃ i : Fin k, e_end + 1 < z_base.length ∧ z_base[e_end]? = some (.beta i) ∧ z_base[e_end + 1]? = some .A)

/-- Base-case helper for `sigma_square_structure`: given `z_prev = sigmaIter k hk T' [.A]` (possibly flipped)
    containing `u ++ [beta (k - 1)] ++ u` at `a_u .. m_idx .. e_u` where at least one outer neighbor is `.B`
    and neither outer neighbor is `beta (k - 1)`, lift `u` via `sigmaList` to `W₀` satisfying all base invariants. -/
lemma sigma_square_base_case {k : ℕ} {hk : 2 ≤ k} {T' : ℕ} (s_flip : Bool)
    {a_u m_idx : ℕ}
    (hzm_lt : m_idx < (sigmaIter k (by omega) T' [.A]).length)
    (he_le : m_idx + 1 + (m_idx - a_u) ≤ (sigmaIter k (by omega) T' [.A]).length)
    (ha_lt : a_u < m_idx)
    (hmid_be : (if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
                else sigmaIter k (by omega) T' [.A])[m_idx]? = some (.beta ⟨k - 1, by omega⟩))
    (hu_eq : ((if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
               else sigmaIter k (by omega) T' [.A]).drop a_u).take (m_idx - a_u) =
             ((if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
               else sigmaIter k (by omega) T' [.A]).drop (m_idx + 1)).take (m_idx - a_u))
    (hleft_ne : 0 < a_u → (if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
                else sigmaIter k (by omega) T' [.A])[a_u - 1]? ≠ some (.beta ⟨k - 1, by omega⟩))
    (hright_ne : m_idx + 1 + (m_idx - a_u) < (sigmaIter k (by omega) T' [.A]).length →
                (if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
                 else sigmaIter k (by omega) T' [.A])[m_idx + 1 + (m_idx - a_u)]? ≠ some (.beta ⟨k - 1, by omega⟩))
    (hone_B : (0 < a_u ∧ (if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
                else sigmaIter k (by omega) T' [.A])[a_u - 1]? = some .B) ∨
              (m_idx + 1 + (m_idx - a_u) < (sigmaIter k (by omega) T' [.A]).length ∧
               (if s_flip then (sigmaIter k (by omega) T' [.A]).map flipSym
                else sigmaIter k (by omega) T' [.A])[m_idx + 1 + (m_idx - a_u)]? = some .B)) :
    let hk1 : 1 ≤ k := by omega
    let z_pf := if s_flip then (sigmaIter k hk1 T' [.A]).map flipSym else sigmaIter k hk1 T' [.A]
    let z_f := if s_flip then (sigmaIter k hk1 (T' + 1) [.A]).map flipSym else sigmaIter k hk1 (T' + 1) [.A]
    let u := (z_pf.drop a_u).take (m_idx - a_u)
    let W₀ := sigmaList k hk1 u
    let s_start := symPos k hk1 z_pf a_u
    let b_M := s_start + W₀.length
    let e_end := b_M + 1 + W₀.length
    sigmaIter k hk1 k [.A] <+: W₀ ∧
    sigmaIter k hk1 k [.A] <:+ W₀ ∧
    b_M = symPos k hk1 z_pf m_idx ∧
    e_end ≤ z_f.length ∧
    z_f[b_M]? = some .B ∧
    (z_f.drop s_start).take W₀.length = W₀ ∧
    (z_f.drop (b_M + 1)).take W₀.length = W₀ ∧
    LeftFlankOK k hk1 z_f s_start ∧
    RightFlankOK k hk1 z_f e_end := by
  have hk1 : 1 ≤ k := by omega
  set z_orig := sigmaIter k hk1 T' [.A]
  set z_pf := if s_flip then z_orig.map flipSym else z_orig
  set z_f := if s_flip then (sigmaIter k hk1 (T' + 1) [.A]).map flipSym else sigmaIter k hk1 (T' + 1) [.A]
  have hz_f_eq : z_f = sigmaList k hk1 z_pf := by
    dsimp only [z_f, z_pf, z_orig]
    cases s_flip
    · rfl
    · simp only [↓reduceIte, sigmaIter, sigmaList_map_flip]
  have hzpf_len : z_pf.length = z_orig.length := by dsimp only [z_pf]; cases s_flip <;> simp
  have hzpf_val : ValidZ k hk1 z_pf := by
    have h0 := validZ_sigmaIter T' (validZ_singleton_A k hk1)
    dsimp only [z_pf]; cases s_flip
    · exact h0
    · exact h0.map_flip
  set u := (z_pf.drop a_u).take (m_idx - a_u)
  have hu_len : u.length = m_idx - a_u := by simp [u]; omega
  set W₀ := sigmaList k hk1 u
  set s_start := symPos k hk1 z_pf a_u
  set b_M := s_start + W₀.length
  set e_end := b_M + 1 + W₀.length
  -- Fact L1 + L2 on `z_pf[m_idx] = beta (k - 1)`!
  set w := sigmaIter k hk1 (k - 1) [.A]
  have hflank_w : w.length ≤ m_idx ∧
      (z_pf.drop (m_idx - w.length)).take w.length = w ∧
      (z_pf.drop (m_idx + 1)).take w.length = w := by
    have hfl := sigmaIter_A_flanking k hk1 T'
    dsimp only [z_pf] at hmid_be ⊢
    cases s_flip
    · exact hfl.1 m_idx ⟨k - 1, by omega⟩ hmid_be
    · simp only [↓reduceIte, List.getElem?_map] at hmid_be
      have hget_orig : z_orig[m_idx]? = some (.alpha ⟨k - 1, by omega⟩) := by
        cases hx : z_orig[m_idx]? with
        | none => simp [hx] at hmid_be
        | some s =>
          rw [hx] at hmid_be
          cases s with
          | alpha j => simp [flipSym] at hmid_be; rw [hmid_be]
          | _ => simp [flipSym] at hmid_be
      rcases hfl.2 m_idx ⟨k - 1, by omega⟩ hget_orig with ⟨h1, h2, h3⟩
      have hw_map : (sigmaIter k hk1 (k - 1) [.B]).map flipSym = w := by
        rw [← sigmaIter_map_flip]; rfl
      have hlen_B : (sigmaIter k hk1 (k - 1) [.B]).length = w.length := by
        rw [← hw_map, List.length_map]
      rw [hlen_B] at h1 h2 h3
      refine ⟨h1, ?_, ?_⟩
      · simp only [↓reduceIte]; rw [← List.map_drop, ← List.map_take, h2, hw_map]
      · simp only [↓reduceIte]; rw [← List.map_drop, ← List.map_take, h3, hw_map]
  have hw_le_u : w.length ≤ u.length := by
    by_contra hlt_u
    have hQlt := (sigmaIter_A_Q_level_lt k hk1 (j := k - 1) (by omega)).1
    rcases hone_B with ⟨ha0, hBL⟩ | ⟨he_lt, hBR⟩
    · have hidx : a_u - 1 - (m_idx - w.length) < w.length := by omega
      have hget : w[a_u - 1 - (m_idx - w.length)]'hidx = .B := by
        apply getElem_of_getElem?_eq_some
        have hg := congrArg (fun l => l[a_u - 1 - (m_idx - w.length)]?) hflank_w.2.1
        rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
            show m_idx - w.length + (a_u - 1 - (m_idx - w.length)) = a_u - 1 by omega] at hg
        rw [← hg]; exact hBL
      exact hQlt (hget ▸ List.getElem_mem hidx)
    · have hidx : m_idx - a_u < w.length := by omega
      have hget : w[m_idx - a_u]'hidx = .B := by
        apply getElem_of_getElem?_eq_some
        have hg := congrArg (fun l => l[m_idx - a_u]?) hflank_w.2.2
        rw [List.getElem?_take_of_lt hidx, List.getElem?_drop] at hg
        rw [← hg]; exact hBR
      exact hQlt (hget ▸ List.getElem_mem hidx)
  have hw_pre_u : w <+: u := by
    refine ⟨u.drop w.length, ?_⟩
    have htk : u.take w.length = w := by
      rw [hu_eq, List.take_take, Nat.min_eq_left (by omega), hflank_w.2.2]
    exact (congrArg (· ++ u.drop w.length) htk.symm).trans (List.take_append_drop _ _)
  have hw_suf_u : w <:+ u := by
    refine ⟨u.take (u.length - w.length), ?_⟩
    have hdp : u.drop (u.length - w.length) = w := by
      have h1 : u = (z_pf.drop a_u).take (m_idx - a_u) := rfl
      rw [h1, List.drop_take, List.drop_drop,
          show a_u + (u.length - w.length) = m_idx - w.length by omega,
          show m_idx - a_u - (u.length - w.length) = w.length by omega, hflank_w.2.1]
    exact (congrArg (u.take (u.length - w.length) ++ ·) hdp.symm).trans (List.take_append_drop _ _)
  have hsig_w : sigmaList k hk1 w = sigmaIter k hk1 k [.A] := by
    have h1 : sigmaIter k hk1 ((k - 1) + 1) [.A] = sigmaList k hk1 w := rfl
    rw [show (k - 1) + 1 = k by omega] at h1
    exact h1.symm
  have hW_pre : sigmaIter k hk1 k [.A] <+: W₀ := by
    rcases hw_pre_u with ⟨rest, hrest⟩
    exact ⟨sigmaList k hk1 rest, by rw [← hsig_w, ← sigmaList_append, hrest]⟩
  have hW_suf : sigmaIter k hk1 k [.A] <:+ W₀ := by
    rcases hw_suf_u with ⟨rest, hrest⟩
    exact ⟨sigmaList k hk1 rest, by rw [← hsig_w, ← sigmaList_append, hrest]⟩
  have hbM_eq : b_M = symPos k hk1 z_pf m_idx := by
    dsimp only [b_M, s_start, W₀]; unfold symPos
    have h1 : z_pf.take m_idx = z_pf.take a_u ++ u := by
      calc z_pf.take m_idx = z_pf.take (a_u + (m_idx - a_u)) := by congr 1; omega
        _ = z_pf.take a_u ++ (z_pf.drop a_u).take (m_idx - a_u) := List.take_add
    rw [h1, sigmaList_append, List.length_append]
  have hstep_m : symPos k hk1 z_pf (m_idx + 1) = b_M + 1 := by
    rw [symPos_succ k hk1 (by omega : m_idx < z_pf.length), ← hbM_eq]
    rw [getElem_of_getElem?_eq_some (by omega) hmid_be]
    simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
  have he_eq : e_end = symPos k hk1 z_pf (m_idx + 1 + (m_idx - a_u)) := by
    dsimp only [e_end, W₀]; unfold symPos at hstep_m ⊢
    have h1 : z_pf.take (m_idx + 1 + (m_idx - a_u)) = z_pf.take (m_idx + 1) ++ u := by
      rw [List.take_add, hu_eq]
    rw [h1, sigmaList_append, List.length_append, hstep_m]
  have hget_at : ∀ (p : ℕ) (hp : p < z_pf.length) (d : ℕ) (hd : d < (sigma k hk1 (z_pf[p]'hp)).length),
      z_f[symPos k hk1 z_pf p + d]? = some ((sigma k hk1 (z_pf[p]'hp))[d]'hd) := by
    intro p hp d hd; rw [hz_f_eq]; exact flatMap_getElem?_at (sigma k hk1) z_pf hp hd
  have he_le_zf : e_end ≤ z_f.length := by
    rw [he_eq, hz_f_eq, ← symPos_last k hk1 z_pf]
    rcases eq_or_lt_of_le (show m_idx + 1 + (m_idx - a_u) ≤ z_pf.length by omega) with he | hlt
    · rw [he]
    · exact (symPos_strictMono k hk1 z_pf hlt (le_refl _)).le
  have hbM_B : z_f[b_M]? = some .B := by
    rw [hbM_eq]
    have hg := hget_at m_idx (by omega) 0 (sigma_length_pos k hk1 _)
    rw [Nat.add_zero] at hg; rw [hg]
    rw [getElem_of_getElem?_eq_some (by omega) hmid_be]
    simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
  have hslice1 : (z_f.drop s_start).take W₀.length = W₀ := by
    have hsp : z_pf = z_pf.take a_u ++ u ++ z_pf.drop m_idx := by
      calc z_pf = z_pf.take m_idx ++ z_pf.drop m_idx := (List.take_append_drop _ _).symm
        _ = z_pf.take (a_u + (m_idx - a_u)) ++ z_pf.drop m_idx := by congr 2; omega
        _ = z_pf.take a_u ++ u ++ z_pf.drop m_idx := by rw [List.take_add]
    have hsp_sig : z_f = sigmaList k hk1 (z_pf.take a_u) ++ W₀ ++ sigmaList k hk1 (z_pf.drop m_idx) := by
      rw [hz_f_eq]; conv_lhs => rw [hsp]; simp only [sigmaList_append, W₀]
    rw [hsp_sig]; dsimp only [s_start]; unfold symPos
    rw [List.append_assoc, List.drop_left, List.take_left]
  have hslice2 : (z_f.drop (b_M + 1)).take W₀.length = W₀ := by
    have hsp : z_pf = z_pf.take (m_idx + 1) ++ u ++ z_pf.drop (m_idx + 1 + (m_idx - a_u)) := by
      calc z_pf = z_pf.take (m_idx + 1 + (m_idx - a_u)) ++ z_pf.drop (m_idx + 1 + (m_idx - a_u)) :=
            (List.take_append_drop _ _).symm
        _ = z_pf.take (m_idx + 1) ++ u ++ z_pf.drop (m_idx + 1 + (m_idx - a_u)) := by
            rw [List.take_add, hu_eq]
    have hsp_sig : z_f = sigmaList k hk1 (z_pf.take (m_idx + 1)) ++ W₀ ++
        sigmaList k hk1 (z_pf.drop (m_idx + 1 + (m_idx - a_u))) := by
      rw [hz_f_eq]; conv_lhs => rw [hsp]; simp only [sigmaList_append, W₀]
    rw [hsp_sig, ← hstep_m]; unfold symPos
    rw [List.append_assoc, List.drop_left, List.take_left]
  -- LeftFlankOK
  have hleft_ok : LeftFlankOK k hk1 z_f s_start := by
    by_cases ha0 : a_u = 0
    · left; subst ha0; rfl
    · have ha_pos : 0 < a_u := by omega
      have ha1_lt : a_u - 1 < z_pf.length := by omega
      have hza_A : z_pf[a_u]'(by omega) = .A := by
        have hfl := (hzpf_val.beta_flank m_idx ⟨k - 1, by omega⟩ hmid_be).2.2
        have hu0 : u[0]'(by omega) = .A := by
          apply getElem_of_getElem?_eq_some
          rw [hu_eq, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]; exact hfl
        apply getElem_of_getElem?_eq_some
        have h1 : u[0]? = z_pf[a_u]? := by
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
        rw [← h1, List.getElem?_eq_getElem (by omega), hu0]
      cases hx : z_pf[a_u - 1]'ha1_lt with
      | A =>
        exfalso
        exact hzpf_val.no_AA (a_u - 1) ⟨by rw [List.getElem?_eq_getElem ha1_lt, hx],
          by rw [show a_u - 1 + 1 = a_u by omega, List.getElem?_eq_getElem (by omega), hza_A]⟩
      | alpha j =>
        exfalso
        have hfl := (hzpf_val.alpha_flank (a_u - 1) j (by rw [List.getElem?_eq_getElem ha1_lt, hx])).2.2
        rw [show a_u - 1 + 1 = a_u by omega, List.getElem?_eq_getElem (by omega), hza_A] at hfl
        simp at hfl
      | B =>
        right; left
        have hstep : s_start = symPos k hk1 z_pf (a_u - 1) + 3 := by
          have := symPos_succ k hk1 ha1_lt
          rw [show a_u - 1 + 1 = a_u by omega, hx] at this; simp [sigma] at this; exact this
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [show s_start - 3 = symPos k hk1 z_pf (a_u - 1) + 0 by omega]
          simpa [hx, sigma] using hget_at (a_u - 1) ha1_lt 0 (by rw [hx]; simp [sigma])
        · rw [show s_start - 2 = symPos k hk1 z_pf (a_u - 1) + 1 by omega]
          simpa [hx, sigma] using hget_at (a_u - 1) ha1_lt 1 (by rw [hx]; simp [sigma])
        · rw [show s_start - 1 = symPos k hk1 z_pf (a_u - 1) + 2 by omega]
          simpa [hx, sigma] using hget_at (a_u - 1) ha1_lt 2 (by rw [hx]; simp [sigma])
      | beta j =>
        have hj_lt : j.val + 1 < k := by
          by_contra hge
          apply hleft_ne ha_pos
          rw [List.getElem?_eq_getElem ha1_lt, hx]
          congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
        right; right
        have hfl := hzpf_val.beta_flank (a_u - 1) j (by rw [List.getElem?_eq_getElem ha1_lt, hx])
        have ha2 : 2 ≤ a_u := by omega
        have hz2_A : z_pf[a_u - 2]'(by omega) = .A :=
          getElem_of_getElem?_eq_some (by omega) (by simpa [show a_u - 1 - 1 = a_u - 2 by omega] using hfl.2.1)
        have hstep1 : symPos k hk1 z_pf (a_u - 1) = symPos k hk1 z_pf (a_u - 2) + 3 := by
          have := symPos_succ k hk1 (z := z_pf) (t := a_u - 2) (by omega)
          rw [show a_u - 2 + 1 = a_u - 1 by omega, hz2_A] at this; simp [sigma] at this; exact this
        have hstep2 : s_start = symPos k hk1 z_pf (a_u - 1) + 1 := by
          have := symPos_succ k hk1 ha1_lt
          rw [show a_u - 1 + 1 = a_u by omega, hx] at this; simp [sigma, hj_lt] at this; exact this
        refine ⟨⟨j.val + 1, hj_lt⟩, by omega, ?_, ?_⟩
        · rw [show s_start - 2 = symPos k hk1 z_pf (a_u - 2) + 2 by omega]
          simpa [hz2_A, sigma] using hget_at (a_u - 2) (by omega) 2 (by rw [hz2_A]; simp [sigma])
        · rw [show s_start - 1 = symPos k hk1 z_pf (a_u - 1) + 0 by omega]
          simpa [hx, sigma, hj_lt] using hget_at (a_u - 1) ha1_lt 0 (by rw [hx]; simp [sigma, hj_lt])
  -- RightFlankOK
  have hright_ok : RightFlankOK k hk1 z_f e_end := by
    set e_p := m_idx + 1 + (m_idx - a_u)
    by_cases hend : e_p = z_pf.length
    · left; rw [he_eq, hend, hz_f_eq, symPos_last]
    · have hep_lt : e_p < z_pf.length := by omega
      have hze1_A : z_pf[e_p - 1]'(by omega) = .A := by
        have hfl := (hzpf_val.beta_flank m_idx ⟨k - 1, by omega⟩ hmid_be).2.1
        have hu_last : u[u.length - 1]'(by omega) = .A := by
          apply getElem_of_getElem?_eq_some
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              show a_u + (u.length - 1) = m_idx - 1 by omega]; exact hfl
        apply getElem_of_getElem?_eq_some
        have h1 : u[u.length - 1]? = z_pf[e_p - 1]? := by
          have hg := congrArg (fun l => l[u.length - 1]?) hu_eq
          conv_rhs at hg => rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              show m_idx + 1 + (u.length - 1) = e_p - 1 by omega]
          exact hg
        rw [← h1, List.getElem?_eq_getElem (by omega), hu_last]
      cases hx : z_pf[e_p]'hep_lt with
      | A =>
        exfalso
        exact hzpf_val.no_AA (e_p - 1) ⟨by rw [List.getElem?_eq_getElem (by omega), hze1_A],
          by rw [show e_p - 1 + 1 = e_p by omega, List.getElem?_eq_getElem hep_lt, hx]⟩
      | alpha j =>
        exfalso
        have hfl := (hzpf_val.alpha_flank e_p j (by rw [List.getElem?_eq_getElem hep_lt, hx])).2.1
        rw [List.getElem?_eq_getElem (by omega), hze1_A] at hfl; simp at hfl
      | B =>
        right; left
        have hstep : symPos k hk1 z_pf (e_p + 1) = e_end + 3 := by
          rw [symPos_succ k hk1 hep_lt, ← he_eq, hx]; simp [sigma]
        have hle_end : symPos k hk1 z_pf (e_p + 1) ≤ z_f.length := by
          rw [hz_f_eq, ← symPos_last k hk1 z_pf]
          rcases eq_or_lt_of_le (show e_p + 1 ≤ z_pf.length by omega) with he | hlt
          · rw [he]
          · exact (symPos_strictMono k hk1 z_pf hlt (le_refl _)).le
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [he_eq]; simpa [hx, sigma] using hget_at e_p hep_lt 0 (by rw [hx]; simp [sigma])
        · rw [he_eq]; simpa [hx, sigma] using hget_at e_p hep_lt 1 (by rw [hx]; simp [sigma])
        · rw [he_eq]; simpa [hx, sigma] using hget_at e_p hep_lt 2 (by rw [hx]; simp [sigma])
      | beta j =>
        have hj_lt : j.val + 1 < k := by
          by_contra hge
          apply hright_ne (by omega)
          rw [List.getElem?_eq_getElem hep_lt, hx]
          congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
        right; right
        have hfl := (hzpf_val.beta_flank e_p j (by rw [List.getElem?_eq_getElem hep_lt, hx])).2.2
        have hep1_lt : e_p + 1 < z_pf.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
        have hz1_A : z_pf[e_p + 1]'hep1_lt = .A := getElem_of_getElem?_eq_some hep1_lt hfl
        have hstep1 : symPos k hk1 z_pf (e_p + 1) = e_end + 1 := by
          rw [symPos_succ k hk1 hep_lt, ← he_eq, hx]; simp [sigma, hj_lt]
        have hstep2 : symPos k hk1 z_pf (e_p + 2) = e_end + 4 := by
          rw [symPos_succ k hk1 hep1_lt, hstep1, hz1_A]; simp [sigma]
        have hle_end : symPos k hk1 z_pf (e_p + 2) ≤ z_f.length := by
          rw [hz_f_eq, ← symPos_last k hk1 z_pf]
          rcases eq_or_lt_of_le (show e_p + 2 ≤ z_pf.length by omega) with he | hlt
          · rw [he]
          · exact (symPos_strictMono k hk1 z_pf hlt (le_refl _)).le
        refine ⟨⟨j.val + 1, hj_lt⟩, by omega, ?_, ?_⟩
        · rw [he_eq]; simpa [hx, sigma, hj_lt] using hget_at e_p hep_lt 0 (by rw [hx]; simp [sigma, hj_lt])
        · rw [← hstep1]; simpa [hz1_A, sigma] using hget_at (e_p + 1) hep1_lt 0 (by rw [hz1_A]; simp [sigma])
  exact ⟨hW_pre, hW_suf, hbM_eq, he_le_zf, hbM_B, hslice1, hslice2, hleft_ok, hright_ok⟩

/-- Inductive-step helper for `sigma_square_structure`: lifts a base structure at `(i₀', q')` in
    `z_prev = sigmaIter k hk T' [.A]` up one `σ_k`-iteration to `(i₀, q_z)` in `sigmaList z_prev`. -/
lemma sigma_square_ind_step {k : ℕ} {hk : 2 ≤ k} {T' i₀ q_z i₀' q' : ℕ}
    (hq'1 : 1 ≤ q')
    (hi₀'_bound : i₀' + 2 * q' ≤ (sigmaIter k (by omega) T' [.A]).length)
    (hsq_prev : ((sigmaIter k (by omega) T' [.A]).drop i₀').take q' =
                ((sigmaIter k (by omega) T' [.A]).drop (i₀' + q')).take q')
    (hshift_i₀' : symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (i₀' + q') =
                  symPos k (by omega) (sigmaIter k (by omega) T' [.A]) i₀' + q_z)
    (hsym_lo : symPos k (by omega) (sigmaIter k (by omega) T' [.A]) i₀' ≤ i₀ + 1)
    (hsym_hi : i₀ < symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (i₀' + 1) ∨
               (i₀ = symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (i₀' + 1) ∧
                (sigma k (by omega) ((sigmaIter k (by omega) T' [.A])[i₀']'(by omega))).length = 1))
    {n' : ℕ} (hn' : n' ≤ T') (s_flip : Bool) (W₀ : List (Sym k)) (s_start : ℕ)
    (hW_pre : sigmaIter k (by omega) k [.A] <+: W₀)
    (hW_suf : sigmaIter k (by omega) k [.A] <:+ W₀)
    (hq'_len : q' = (sigmaIter k (by omega) n' (.B :: W₀)).length)
    (he_le : s_start + W₀.length + 1 + W₀.length ≤
             (if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
              else sigmaIter k (by omega) (T' - n') [.A]).length)
    (hbM_B : (if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
              else sigmaIter k (by omega) (T' - n') [.A])[s_start + W₀.length]? = some .B)
    (hslice1 : ((if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
                 else sigmaIter k (by omega) (T' - n') [.A]).drop s_start).take W₀.length = W₀)
    (hslice2 : ((if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
                 else sigmaIter k (by omega) (T' - n') [.A]).drop (s_start + W₀.length + 1)).take W₀.length = W₀)
    (hpS'_lt : (sigmaIter k (by omega) n' ((if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
                else sigmaIter k (by omega) (T' - n') [.A]).take s_start)).length < i₀' + q')
    (hi₀'_lt : i₀' < (sigmaIter k (by omega) n' ((if s_flip then (sigmaIter k (by omega) (T' - n') [.A]).map flipSym
                else sigmaIter k (by omega) (T' - n') [.A]).take s_start)).length +
                (sigmaIter k (by omega) n' W₀).length) :
    let hk1 : 1 ≤ k := by omega
    let z_base := if s_flip then (sigmaIter k hk1 (T' - n') [.A]).map flipSym
                  else sigmaIter k hk1 (T' - n') [.A]
    q_z = (sigmaIter k hk1 (n' + 1) (.B :: W₀)).length ∧
    (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length < i₀ + q_z ∧
    i₀ < (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length + (sigmaIter k hk1 (n' + 1) W₀).length := by
  have hk1 : 1 ≤ k := by omega
  set z_prev := sigmaIter k hk1 T' [.A]
  set z_base := if s_flip then (sigmaIter k hk1 (T' - n') [.A]).map flipSym
                else sigmaIter k hk1 (T' - n') [.A]
  set b_M := s_start + W₀.length
  set e_end := b_M + 1 + W₀.length
  set p_S' := (sigmaIter k hk1 n' (z_base.take s_start)).length
  set z_prev_f := sigmaIter k hk1 n' z_base
  have hz_prev_f_eq : z_prev_f = if s_flip then z_prev.map flipSym else z_prev := by
    dsimp only [z_prev_f, z_base, z_prev]
    cases s_flip
    · simp [← sigmaIter_add, show n' + (T' - n') = T' by omega]
    · simp [sigmaIter_map_flip, ← sigmaIter_add, show n' + (T' - n') = T' by omega]
  have hlen_flip : ∀ w : List (Sym k), (sigmaList k hk1 (w.map flipSym)).length = (sigmaList k hk1 w).length := by
    intro w; rw [sigmaList_map_flip, List.length_map]
  have hsym_flip : ∀ t, symPos k hk1 z_prev_f t = symPos k hk1 z_prev t := by
    intro t; unfold symPos; rw [hz_prev_f_eq]; cases s_flip
    · rfl
    · simp only [↓reduceIte]; rw [← List.map_take, hlen_flip]
  have hzpf_len : z_prev_f.length = z_prev.length := by
    rw [hz_prev_f_eq]; cases s_flip <;> simp
  have hzb_split : z_base = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by
    have h1 : z_base.take b_M = z_base.take s_start ++ W₀ := by
      calc z_base.take b_M = z_base.take s_start ++ (z_base.drop s_start).take W₀.length := List.take_add
        _ = z_base.take s_start ++ W₀ := by rw [hslice1]
    have hbM_lt : b_M < z_base.length := by omega
    have h2 : z_base.take e_end = z_base.take b_M ++ [.B] ++ W₀ := by
      calc z_base.take e_end
          = z_base.take (b_M + 1) ++ (z_base.drop (b_M + 1)).take W₀.length := List.take_add
        _ = z_base.take b_M ++ [z_base[b_M]'hbM_lt] ++ W₀ := by
              rw [hslice2, List.take_succ_eq_append_getElem hbM_lt]
        _ = z_base.take b_M ++ [.B] ++ W₀ := by
              rw [getElem_of_getElem?_eq_some hbM_lt hbM_B]
    calc z_base = z_base.take e_end ++ z_base.drop e_end := (List.take_append_drop _ _).symm
      _ = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by rw [h2, h1]
  have hzpf_split : z_prev_f = sigmaIter k hk1 n' (z_base.take s_start) ++
      sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' [.B] ++ sigmaIter k hk1 n' W₀ ++
      sigmaIter k hk1 n' (z_base.drop e_end) := by
    dsimp only [z_prev_f]; conv_lhs => rw [hzb_split]
    simp only [sigmaIter_append]
  have hq'_sum : q' = (sigmaIter k hk1 n' W₀).length + (sigmaIter k hk1 n' [.B]).length := by
    rw [hq'_len]
    have h1 : sigmaIter k hk1 n' (.B :: W₀) = sigmaIter k hk1 n' [.B] ++ sigmaIter k hk1 n' W₀ := by
      rw [← sigmaIter_append]; rfl
    rw [h1, List.length_append]; omega
  have hqz_eq_n1 : q_z = (sigmaIter k hk1 (n' + 1) (.B :: W₀)).length := by
    have h1 : q_z = (sigmaList k hk1 ((z_prev.drop i₀').take q')).length := by
      have hsp : z_prev.take (i₀' + q') = z_prev.take i₀' ++ (z_prev.drop i₀').take q' := List.take_add
      have := congrArg (fun l => (sigmaList k hk1 l).length) hsp
      rw [sigmaList_append, List.length_append] at this
      change symPos k hk1 z_prev (i₀' + q') = symPos k hk1 z_prev i₀' + _ at this
      omega
    have h1f : (sigmaList k hk1 ((z_prev.drop i₀').take q')).length =
        (sigmaList k hk1 ((z_prev_f.drop i₀').take q')).length := by
      rw [hz_prev_f_eq]; cases s_flip
      · rfl
      · simp only [↓reduceIte]; rw [← List.map_drop, ← List.map_take, hlen_flip]
    have h2f : (sigmaList k hk1 ((z_prev_f.drop p_S').take q')).length =
        (sigmaIter k hk1 (n' + 1) (.B :: W₀)).length := by
      have hslice : (z_prev_f.drop p_S').take q' = sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' [.B] := by
        rw [hzpf_split]
        have hrew : sigmaIter k hk1 n' (z_base.take s_start) ++ sigmaIter k hk1 n' W₀ ++
            sigmaIter k hk1 n' [.B] ++ sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' (z_base.drop e_end) =
            sigmaIter k hk1 n' (z_base.take s_start) ++
            ((sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' [.B]) ++
              (sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' (z_base.drop e_end))) := by
          simp [List.append_assoc]
        rw [hrew, List.drop_left]
        have hlen_wb : (sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' [.B]).length = q' := by
          simp [hq'_sum]
        rw [← hlen_wb, List.take_left]
      rw [hslice, sigmaList_append, List.length_append]
      have hB_cons : sigmaIter k hk1 (n' + 1) (.B :: W₀) =
          sigmaList k hk1 (sigmaIter k hk1 n' [.B]) ++ sigmaList k hk1 (sigmaIter k hk1 n' W₀) := by
        change sigmaList k hk1 (sigmaIter k hk1 n' ([.B] ++ W₀)) = _
        rw [sigmaIter_append, sigmaList_append]
      rw [hB_cons, List.length_append]; omega
    rw [h1, h1f, ← h2f]
    apply flatMap_length_of_periodic_shift (sigma k hk1) (z := z_prev_f)
    · omega
    · rw [hzpf_split]; simp only [List.length_append]; omega
    · intro j hj1 hj2
      by_cases hja : i₀' ≤ j
      · have hsq_j : z_prev[j]? = z_prev[j + q']? := by
          have := congrArg (fun l => l[j - i₀']?) hsq_prev
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop,
              show i₀' + (j - i₀') = j by omega,
              show i₀' + q' + (j - i₀') = j + q' by omega] at this
          exact this
        rw [hz_prev_f_eq]; cases s_flip
        · exact hsq_j
        · simp only [↓reduceIte, List.getElem?_map, hsq_j]
      · set uW := sigmaIter k hk1 n' W₀
        set uB := sigmaIter k hk1 n' [.B]
        have hq'_wb : q' = uW.length + uB.length := hq'_sum
        have hjp : p_S' ≤ j ∧ j < p_S' + uW.length := by omega
        have hg1 : z_prev_f[j]? = uW[j - p_S']? := by
          rw [hzpf_split]; simp only [List.append_assoc]
          rw [List.getElem?_append_right hjp.1, List.getElem?_append_left (by omega)]
        have hg2 : z_prev_f[j + q']? = uW[j - p_S']? := by
          rw [hzpf_split]
          have hrew : sigmaIter k hk1 n' (z_base.take s_start) ++ uW ++ uB ++ uW ++
              sigmaIter k hk1 n' (z_base.drop e_end) =
              (sigmaIter k hk1 n' (z_base.take s_start) ++ uW ++ uB) ++
              (uW ++ sigmaIter k hk1 n' (z_base.drop e_end)) := by simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp only [List.length_append]; change p_S' + uW.length + uB.length ≤ j + q'; omega)]
          have hsub : j + q' - (sigmaIter k hk1 n' (z_base.take s_start) ++ uW ++ uB).length = j - p_S' := by
            simp only [List.length_append]; change j + q' - (p_S' + uW.length + uB.length) = j - p_S'; omega
          rw [hsub, List.getElem?_append_left (by omega)]
        rw [hg1, hg2]
  have hW_first_last : 0 < (sigmaIter k hk1 n' W₀).length ∧
      (sigmaIter k hk1 n' W₀)[0]? = some .A ∧
      (sigmaIter k hk1 n' W₀)[(sigmaIter k hk1 n' W₀).length - 1]? = some .A := by
    rcases hW_pre with ⟨r1, hr1⟩
    rcases hW_suf with ⟨r2, hr2⟩
    rcases sigmaIter_A_first_last k hk1 (n' + k) with ⟨hpos, hf, hl⟩
    have heq1 : sigmaIter k hk1 n' W₀ = sigmaIter k hk1 (n' + k) [.A] ++ sigmaIter k hk1 n' r1 := by
      rw [← hr1, sigmaIter_append, ← sigmaIter_add]
    have heq2 : sigmaIter k hk1 n' W₀ = sigmaIter k hk1 n' r2 ++ sigmaIter k hk1 (n' + k) [.A] := by
      rw [← hr2, sigmaIter_append, ← sigmaIter_add]
    refine ⟨by rw [heq1, List.length_append]; omega, ?_, ?_⟩
    · rw [heq1, List.getElem?_append_left hpos]; exact hf
    · rw [heq2, List.length_append, List.getElem?_append_right (by omega),
          show (sigmaIter k hk1 n' r2).length + (sigmaIter k hk1 (n' + k) [.A]).length - 1 -
            (sigmaIter k hk1 n' r2).length = (sigmaIter k hk1 (n' + k) [.A]).length - 1 by omega]
      exact hl
  have hpS_eq : (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length = symPos k hk1 z_prev p_S' := by
    rw [← hsym_flip p_S']; unfold symPos
    have htk : z_prev_f.take p_S' = sigmaIter k hk1 n' (z_base.take s_start) := by
      rw [hzpf_split]; simp only [List.append_assoc]; exact List.take_left
    rw [htk]; rfl
  have hpos_pS'_lt : p_S' < z_prev.length := by
    have : p_S' < z_prev_f.length := by rw [hzpf_split]; simp; omega
    omega
  have hpS'_sig3 : (sigma k hk1 (z_prev[p_S']'hpos_pS'_lt)).length = 3 := by
    have hget : z_prev_f[p_S']? = some .A := by
      rw [hzpf_split]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left hW_first_last.1]
      exact hW_first_last.2.1
    rw [hz_prev_f_eq] at hget
    cases s_flip
    · simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hpos_pS'_lt] at hget
      rw [Option.some.inj hget]; rfl
    · simp only [↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hpos_pS'_lt] at hget
      cases hx : z_prev[p_S']'hpos_pS'_lt with
      | B => rfl
      | A => simp [hx, flipSym] at hget
      | beta j => simp [hx, flipSym] at hget
      | alpha j => simp [hx, flipSym] at hget
  have hpos7_1 : (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length < i₀ + q_z := by
    rw [hpS_eq]
    have hs := symPos_succ k hk1 hpos_pS'_lt
    rw [hpS'_sig3] at hs
    have hle' : symPos k hk1 z_prev (p_S' + 1) ≤ symPos k hk1 z_prev (i₀' + q') := by
      rcases eq_or_lt_of_le (show p_S' + 1 ≤ i₀' + q' by omega) with he | hlt
      · rw [he]
      · exact (symPos_strictMono k hk1 z_prev hlt (by omega)).le
    omega
  have hpos7_2 : i₀ < (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length +
      (sigmaIter k hk1 (n' + 1) W₀).length := by
    set M' := p_S' + (sigmaIter k hk1 n' W₀).length
    have hi₀'_lt_M' : i₀' < M' := by dsimp only [M', p_S', z_base]; exact hi₀'_lt
    have hM'_le : M' ≤ z_prev.length := by
      have : M' ≤ z_prev_f.length := by rw [hzpf_split]; simp [M', p_S']
      omega
    have hM'_eq : symPos k hk1 z_prev M' =
        (sigmaIter k hk1 (n' + 1) (z_base.take s_start)).length +
          (sigmaIter k hk1 (n' + 1) W₀).length := by
      rw [← hsym_flip M']; unfold symPos
      have htk : z_prev_f.take M' = sigmaIter k hk1 n' (z_base.take s_start) ++ sigmaIter k hk1 n' W₀ := by
        rw [hzpf_split]
        have hrew : sigmaIter k hk1 n' (z_base.take s_start) ++ sigmaIter k hk1 n' W₀ ++
            sigmaIter k hk1 n' [.B] ++ sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' (z_base.drop e_end) =
            (sigmaIter k hk1 n' (z_base.take s_start) ++ sigmaIter k hk1 n' W₀) ++
            (sigmaIter k hk1 n' [.B] ++ sigmaIter k hk1 n' W₀ ++ sigmaIter k hk1 n' (z_base.drop e_end)) := by
          simp [List.append_assoc]
        rw [hrew]
        have hlenM : (sigmaIter k hk1 n' (z_base.take s_start) ++ sigmaIter k hk1 n' W₀).length = M' := by
          simp [M', p_S']
        rw [← hlenM, List.take_left]
      rw [htk, sigmaList_append, List.length_append]; rfl
    rw [← hM'_eq]
    have hsym_hi' : i₀ < symPos k hk1 z_prev (i₀' + 1) ∨
        (i₀ = symPos k hk1 z_prev (i₀' + 1) ∧ (sigma k hk1 (z_prev[i₀']'(by omega))).length = 1) := hsym_hi
    rcases hsym_hi' with hlt | ⟨heq', hlen1⟩
    · have hle' : symPos k hk1 z_prev (i₀' + 1) ≤ symPos k hk1 z_prev M' := by
        rcases eq_or_lt_of_le (show i₀' + 1 ≤ M' by omega) with he | hlt'
        · rw [he]
        · exact (symPos_strictMono k hk1 z_prev hlt' hM'_le).le
      omega
    · have hne_M : i₀' + 1 ≠ M' := by
        intro heq_M
        have hget_last : z_prev_f[M' - 1]? = some .A := by
          rw [hzpf_split]; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega : p_S' ≤ M' - 1),
              List.getElem?_append_left (by omega : M' - 1 - p_S' < (sigmaIter k hk1 n' W₀).length),
              show M' - 1 - p_S' = (sigmaIter k hk1 n' W₀).length - 1 by omega]
          exact hW_first_last.2.2
        rw [show M' - 1 = i₀' by omega, hz_prev_f_eq] at hget_last
        cases s_flip
        · simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem (by omega : i₀' < z_prev.length)] at hget_last
          rw [Option.some.inj hget_last] at hlen1; simp [sigma] at hlen1
        · simp only [↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem (by omega : i₀' < z_prev.length)] at hget_last
          cases hx : z_prev[i₀']'(by omega) with
          | B => rw [hx] at hlen1; simp [sigma] at hlen1
          | A => simp [hx, flipSym] at hget_last
          | beta j => simp [hx, flipSym] at hget_last
          | alpha j => simp [hx, flipSym] at hget_last
      have hlt_sym := symPos_strictMono k hk1 z_prev (show i₀' + 1 < M' by omega) hM'_le
      omega
  exact ⟨hqz_eq_n1, hpos7_1, hpos7_2⟩

/-- Base-case branch (`n = 0`) helper for `sigma_square_structure`: when `t_L + t_R - 1 < p₂ - p₁`,
    `p₁ + t_R = p₂ - t_L = m_idx` is a single `beta (k - 1)` or `alpha (k - 1)` symbol whose
    `σ_k`-image produces a base overlap `W₀ B W₀` (up to `flipSym`) in `z = sigmaList z_prev`. -/
lemma sigma_square_base_branch {k : ℕ} {hk : 2 ≤ k} {T' i₀ q_z p₁ p₂ t_L t_R : ℕ}
    (hp₁ : p₁ < (sigmaIter k (by omega) T' [.A]).length)
    (hp₂ : p₂ < (sigmaIter k (by omega) T' [.A]).length)
    (hp₁_lt_p₂ : p₁ < p₂) (htL_pos : 1 ≤ t_L) (htR_pos : 1 ≤ t_R)
    (hnot_desc : ¬ (p₂ - p₁ ≤ t_L + t_R - 1))
    (hle : i₀ + 2 * q_z ≤ (sigmaList k (by omega) (sigmaIter k (by omega) T' [.A])).length)
    (hqz_eq : q_z = symPos k (by omega) (sigmaIter k (by omega) T' [.A]) p₂ -
                    symPos k (by omega) (sigmaIter k (by omega) T' [.A]) p₁)
    (hi₁_lo : i₀ ≤ symPos k (by omega) (sigmaIter k (by omega) T' [.A]) p₁ + 1)
    (hi₁_hi : symPos k (by omega) (sigmaIter k (by omega) T' [.A]) p₁ + 1 < i₀ + q_z)
    (hsq_get : ∀ j, j < q_z →
      (sigmaList k (by omega) (sigmaIter k (by omega) T' [.A]))[i₀ + j]? =
      (sigmaList k (by omega) (sigmaIter k (by omega) T' [.A]))[i₀ + q_z + j]?)
    (htR_spec2 : (sigmaIter k (by omega) T' [.A]).length ≤ p₂ + t_R ∨
      (sigmaIter k (by omega) T' [.A])[p₁ + t_R]? ≠ (sigmaIter k (by omega) T' [.A])[p₂ + t_R]?)
    (htR_min : ∀ j, j < t_R → p₂ + j < (sigmaIter k (by omega) T' [.A]).length ∧
      (sigmaIter k (by omega) T' [.A])[p₁ + j]? = (sigmaIter k (by omega) T' [.A])[p₂ + j]?)
    (htL_spec2 : p₁ < t_L ∨
      (sigmaIter k (by omega) T' [.A])[p₁ - t_L]? ≠ (sigmaIter k (by omega) T' [.A])[p₂ - t_L]?)
    (htL_min : ∀ j, 1 ≤ j → j < t_L → j ≤ p₁ ∧
      (sigmaIter k (by omega) T' [.A])[p₁ - j]? = (sigmaIter k (by omega) T' [.A])[p₂ - j]?)
    (hshift_R : ∀ j, j ≤ t_R →
      symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₂ + j) =
      symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₁ + j) + q_z)
    (hshift_L : ∀ j, j < t_L →
      symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₂ - j) =
      symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₁ - j) + q_z)
    (hi₀_lb : symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₁ + 1 - t_L) ≤ i₀ + 1)
    (hi₀_ub : i₀ + q_z ≤ symPos k (by omega) (sigmaIter k (by omega) T' [.A]) (p₁ + t_R) + 1) :
    ∃ (n : ℕ) (hn : n ≤ T' + 1) (s_flip : Bool) (W₀ : List (Sym k)) (s_start : ℕ),
      let hk1 : 1 ≤ k := by omega
      let z_base := if s_flip then (sigmaIter k hk1 (T' + 1 - n) [.A]).map flipSym
                    else sigmaIter k hk1 (T' + 1 - n) [.A]
      let b_M := s_start + W₀.length
      let e_end := b_M + 1 + W₀.length
      let p_S := (sigmaIter k hk1 n (z_base.take s_start)).length
      sigmaIter k hk1 k [.A] <+: W₀ ∧
      sigmaIter k hk1 k [.A] <:+ W₀ ∧
      q_z = (sigmaIter k hk1 n (.B :: W₀)).length ∧
      e_end ≤ z_base.length ∧
      z_base[b_M]? = some .B ∧
      (z_base.drop s_start).take W₀.length = W₀ ∧
      (z_base.drop (b_M + 1)).take W₀.length = W₀ ∧
      LeftFlankOK k hk1 z_base s_start ∧
      RightFlankOK k hk1 z_base e_end ∧
      p_S < i₀ + q_z ∧ i₀ < p_S + (sigmaIter k hk1 n W₀).length := by
  have hk1 : 1 ≤ k := by omega
  set z_prev := sigmaIter k hk1 T' [.A]
  set z := sigmaList k hk1 z_prev
  change p₁ < z_prev.length at hp₁
  change p₂ < z_prev.length at hp₂
  change i₀ + 2 * q_z ≤ z.length at hle
  change q_z = symPos k hk1 z_prev p₂ - symPos k hk1 z_prev p₁ at hqz_eq
  change i₀ ≤ symPos k hk1 z_prev p₁ + 1 at hi₁_lo
  change symPos k hk1 z_prev p₁ + 1 < i₀ + q_z at hi₁_hi
  change ∀ j, j < q_z → z[i₀ + j]? = z[i₀ + q_z + j]? at hsq_get
  change z_prev.length ≤ p₂ + t_R ∨ z_prev[p₁ + t_R]? ≠ z_prev[p₂ + t_R]? at htR_spec2
  change ∀ j, j < t_R → p₂ + j < z_prev.length ∧ z_prev[p₁ + j]? = z_prev[p₂ + j]? at htR_min
  change p₁ < t_L ∨ z_prev[p₁ - t_L]? ≠ z_prev[p₂ - t_L]? at htL_spec2
  change ∀ j, 1 ≤ j → j < t_L → j ≤ p₁ ∧ z_prev[p₁ - j]? = z_prev[p₂ - j]? at htL_min
  change ∀ j, j ≤ t_R → symPos k hk1 z_prev (p₂ + j) = symPos k hk1 z_prev (p₁ + j) + q_z at hshift_R
  change ∀ j, j < t_L → symPos k hk1 z_prev (p₂ - j) = symPos k hk1 z_prev (p₁ - j) + q_z at hshift_L
  change symPos k hk1 z_prev (p₁ + 1 - t_L) ≤ i₀ + 1 at hi₀_lb
  change i₀ + q_z ≤ symPos k hk1 z_prev (p₁ + t_R) + 1 at hi₀_ub
  have hz_prev : ValidZ k hk1 z_prev := validZ_sigmaIter T' (validZ_singleton_A k hk1)
  have htL_le : t_L ≤ p₁ + 1 := by
    by_contra hgt
    have := (htL_min (p₁ + 1) (by omega) (by omega)).1; omega
  have hmid_eq : p₁ + t_R = p₂ - t_L := by
    by_contra hne
    have hlt_gap : p₁ + t_R < p₂ - t_L := by omega
    have hsh_L := hshift_L (t_L - 1) (by omega)
    rw [show p₂ - (t_L - 1) = p₂ - t_L + 1 by omega, show p₁ - (t_L - 1) = p₁ + 1 - t_L by omega] at hsh_L
    have hp_lt1 : p₁ + t_R < z_prev.length := by omega
    have hp_lt2 : p₁ + t_R + 1 < z_prev.length := by omega
    have hsum4 : 4 ≤ (sigma k hk1 (z_prev[p₁ + t_R]'hp_lt1)).length +
        (sigma k hk1 (z_prev[p₁ + t_R + 1]'hp_lt2)).length := by
      have hpos1 := sigma_length_pos k hk1 (z_prev[p₁ + t_R]'hp_lt1)
      have hpos2 := sigma_length_pos k hk1 (z_prev[p₁ + t_R + 1]'hp_lt2)
      cases hx : z_prev[p₁ + t_R]'hp_lt1 with
      | A =>
        have h3 : (sigma k hk1 .A).length = 3 := rfl
        rw [h3]; omega
      | B =>
        have h3 : (sigma k hk1 .B).length = 3 := rfl
        rw [h3]; omega
      | beta j =>
        have hfl := (hz_prev.beta_flank (p₁ + t_R) j (by rw [List.getElem?_eq_getElem hp_lt1, hx])).2.2
        have hy : z_prev[p₁ + t_R + 1]'hp_lt2 = .A := getElem_of_getElem?_eq_some hp_lt2 hfl
        have hlen_y : (sigma k hk1 (z_prev[p₁ + t_R + 1]'hp_lt2)).length = 3 := by rw [hy]; rfl
        rw [hx] at hpos1; omega
      | alpha j =>
        have hfl := (hz_prev.alpha_flank (p₁ + t_R) j (by rw [List.getElem?_eq_getElem hp_lt1, hx])).2.2
        have hy : z_prev[p₁ + t_R + 1]'hp_lt2 = .B := getElem_of_getElem?_eq_some hp_lt2 hfl
        have hlen_y : (sigma k hk1 (z_prev[p₁ + t_R + 1]'hp_lt2)).length = 3 := by rw [hy]; rfl
        rw [hx] at hpos1; omega
    have hs1 := symPos_succ k hk1 hp_lt1
    have hs2 := symPos_succ k hk1 hp_lt2
    rw [show p₁ + t_R + 1 + 1 = p₁ + t_R + 2 by omega] at hs2
    have hle_end : symPos k hk1 z_prev (p₁ + t_R + 2) ≤ symPos k hk1 z_prev (p₂ - t_L + 1) := by
      rcases eq_or_lt_of_le (show p₁ + t_R + 2 ≤ p₂ - t_L + 1 by omega) with he | hlt'
      · rw [he]
      · exact (symPos_strictMono k hk1 z_prev hlt' (by omega)).le
    have hsh_R := hshift_R t_R (le_refl _)
    omega
  set m_idx := p₁ + t_R
  set a_u := p₁ + 1 - t_L
  change symPos k hk1 z_prev a_u ≤ i₀ + 1 at hi₀_lb
  change i₀ + q_z ≤ symPos k hk1 z_prev m_idx + 1 at hi₀_ub
  have ha_lt : a_u < m_idx := by omega
  have hm_lt : m_idx < z_prev.length := by omega
  have he_le : m_idx + 1 + (m_idx - a_u) ≤ z_prev.length := by
    have h1 := (htR_min (t_R - 1) (by omega)).1; omega
  have hsh_L := hshift_L (t_L - 1) (by omega)
  rw [show p₂ - (t_L - 1) = m_idx + 1 by omega, show p₁ - (t_L - 1) = a_u by omega] at hsh_L
  have hs_m := symPos_succ k hk1 hm_lt
  have hsig_m_len : (sigma k hk1 (z_prev[m_idx]'hm_lt)).length ≤ 2 := by omega
  have hu_eq : (z_prev.drop a_u).take (m_idx - a_u) = (z_prev.drop (m_idx + 1)).take (m_idx - a_u) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have hj_lt : j < m_idx - a_u := by simp at hj1; omega
      apply getElem_of_getElem?_eq_some
      rw [List.getElem?_eq_getElem hj1, List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      by_cases hle_p1 : a_u + j < p₁
      · have hg := (htL_min (p₁ - (a_u + j)) (by omega) (by omega)).2
        rw [show p₁ - (p₁ - (a_u + j)) = a_u + j by omega,
            show p₂ - (p₁ - (a_u + j)) = m_idx + 1 + j by omega,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
        exact hg
      · have hg := (htR_min ((a_u + j) - p₁) (by omega)).2
        rw [show p₁ + (a_u + j - p₁) = a_u + j by omega,
            show p₂ + (a_u + j - p₁) = m_idx + 1 + j by omega,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
        exact hg
  have hget_at : ∀ (p : ℕ) (hp : p < z_prev.length) (d : ℕ) (hd : d < (sigma k hk1 (z_prev[p]'hp)).length),
      z[symPos k hk1 z_prev p + d]? = some ((sigma k hk1 (z_prev[p]'hp))[d]'hd) :=
    fun p hp d hd => flatMap_getElem?_at (sigma k hk1) z_prev hp hd
  have hone_match :
      (∃ (ha0 : 0 < a_u),
        (sigma k hk1 (z_prev[a_u - 1]'(by omega)))[(sigma k hk1 (z_prev[a_u - 1]'(by omega))).length - 1]'(by have := sigma_length_pos k hk1 (z_prev[a_u - 1]'(by omega)); omega) =
        (sigma k hk1 (z_prev[m_idx]'hm_lt))[(sigma k hk1 (z_prev[m_idx]'hm_lt)).length - 1]'(by have := sigma_length_pos k hk1 (z_prev[m_idx]'hm_lt); omega)) ∨
      (∃ (he_lt : m_idx + 1 + (m_idx - a_u) < z_prev.length),
        (sigma k hk1 (z_prev[m_idx]'hm_lt))[0]'(sigma_length_pos k hk1 _) =
        (sigma k hk1 (z_prev[m_idx + 1 + (m_idx - a_u)]'he_lt))[0]'(sigma_length_pos k hk1 _)) := by
    by_contra hneither
    push Not at hneither
    have hpos_m1 : (sigma k hk1 (z_prev[m_idx]'hm_lt)).length = 1 := by
      have := sigma_length_pos k hk1 (z_prev[m_idx]'hm_lt)
      cases hx : z_prev[m_idx]'hm_lt <;> simp [hx, sigma] at hsig_m_len ⊢
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hL_tight : symPos k hk1 z_prev a_u ≤ i₀ := by
      by_cases ha0 : a_u = 0
      · rw [ha0, symPos_zero]; omega
      · have ha1 : a_u - 1 < z_prev.length := by omega
        have hne := hneither.1 (by omega)
        by_contra hlt_i
        have hi_eq : i₀ = symPos k hk1 z_prev a_u - 1 := by omega
        have hg := hsq_get 0 (by omega)
        simp only [Nat.add_zero] at hg
        have hs1 := symPos_succ k hk1 ha1
        rw [show a_u - 1 + 1 = a_u by omega] at hs1
        have h1 := hget_at (a_u - 1) ha1 ((sigma k hk1 (z_prev[a_u - 1]'ha1)).length - 1)
          (by have := sigma_length_pos k hk1 (z_prev[a_u - 1]'ha1); omega)
        have h2 := hget_at m_idx hm_lt ((sigma k hk1 (z_prev[m_idx]'hm_lt)).length - 1)
          (by have := sigma_length_pos k hk1 (z_prev[m_idx]'hm_lt); omega)
        rw [show symPos k hk1 z_prev (a_u - 1) + ((sigma k hk1 (z_prev[a_u - 1]'ha1)).length - 1) = i₀ by
            have := sigma_length_pos k hk1 (z_prev[a_u - 1]'ha1); omega] at h1
        rw [show symPos k hk1 z_prev m_idx + ((sigma k hk1 (z_prev[m_idx]'hm_lt)).length - 1) = i₀ + q_z by omega] at h2
        rw [h1, h2] at hg; exact hne (Option.some.inj hg)
    have hR_tight : i₀ + q_z ≤ symPos k hk1 z_prev m_idx := by
      have hep : p₂ + t_R = m_idx + 1 + (m_idx - a_u) := by omega
      have hsh := hshift_R t_R (le_refl _)
      rw [show p₁ + t_R = m_idx by omega] at hsh
      by_cases hend : m_idx + 1 + (m_idx - a_u) = z_prev.length
      · have hlast : symPos k hk1 z_prev (p₂ + t_R) = z.length := by
          unfold symPos; rw [List.take_of_length_le (by omega)]
        omega
      · have hep_lt : p₂ + t_R < z_prev.length := by omega
        have hne := hneither.2 (by omega)
        by_contra hgt_i
        have hi_eq : i₀ + q_z = symPos k hk1 z_prev m_idx + 1 := by omega
        have hg := hsq_get (symPos k hk1 z_prev m_idx - i₀) (by omega)
        rw [show i₀ + (symPos k hk1 z_prev m_idx - i₀) = symPos k hk1 z_prev m_idx by omega,
            show i₀ + q_z + (symPos k hk1 z_prev m_idx - i₀) = symPos k hk1 z_prev (p₂ + t_R) by omega] at hg
        have h1 := hget_at m_idx hm_lt 0 (sigma_length_pos k hk1 _)
        have h2 := hget_at (p₂ + t_R) hep_lt 0 (sigma_length_pos k hk1 _)
        rw [Nat.add_zero] at h1 h2
        rw [h1, h2] at hg; apply hne
        have h3 := Option.some.inj hg
        simpa [hep] using h3
    omega
  have hleft_ne : 0 < a_u → z_prev[a_u - 1]? ≠ z_prev[m_idx]? := by
    intro ha0
    rcases htL_spec2 with hlt_p | hne_L
    · omega
    · simpa [show p₁ - t_L = a_u - 1 by omega, show p₂ - t_L = m_idx by omega] using hne_L
  have hright_ne : m_idx + 1 + (m_idx - a_u) < z_prev.length →
      z_prev[m_idx + 1 + (m_idx - a_u)]? ≠ z_prev[m_idx]? := by
    intro hlt_e
    rcases htR_spec2 with hge_e | hne_R
    · omega
    · intro heq; apply hne_R
      simpa [show p₁ + t_R = m_idx by omega, show p₂ + t_R = m_idx + 1 + (m_idx - a_u) by omega] using heq.symm
  have hmid_cases :
      (z_prev[m_idx]'hm_lt = .beta ⟨k - 1, by omega⟩ ∧
        ((0 < a_u ∧ z_prev[a_u - 1]? = some .B) ∨
         (m_idx + 1 + (m_idx - a_u) < z_prev.length ∧ z_prev[m_idx + 1 + (m_idx - a_u)]? = some .B))) ∨
      (z_prev[m_idx]'hm_lt = .alpha ⟨k - 1, by omega⟩ ∧
        ((0 < a_u ∧ z_prev[a_u - 1]? = some .A) ∨
         (m_idx + 1 + (m_idx - a_u) < z_prev.length ∧ z_prev[m_idx + 1 + (m_idx - a_u)]? = some .A))) := by
    rcases hone_match with ⟨ha0, hl_eq⟩ | ⟨he_lt, hr_eq⟩
    · have hne : z_prev[a_u - 1]'(by omega) ≠ z_prev[m_idx]'hm_lt := by
        intro h; exact hleft_ne ha0 (by rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hm_lt, h])
      rcases (sigma_first_last_eq_iff (hk := hk1) hne).2.mp hl_eq with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h2, Or.inl ⟨ha0, by rw [List.getElem?_eq_getElem (by omega), h1]⟩⟩
      · exfalso; rw [h2] at hsig_m_len; simp [sigma] at hsig_m_len
      · left; exact ⟨h2, Or.inl ⟨ha0, by rw [List.getElem?_eq_getElem (by omega), h1]⟩⟩
      · exfalso; rw [h2] at hsig_m_len; simp [sigma] at hsig_m_len
    · have hne : z_prev[m_idx]'hm_lt ≠ z_prev[m_idx + 1 + (m_idx - a_u)]'he_lt := by
        intro h; exact hright_ne he_lt (by rw [List.getElem?_eq_getElem he_lt, List.getElem?_eq_getElem hm_lt, h])
      rcases (sigma_first_last_eq_iff (hk := hk1) hne).1.mp hr_eq with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; rw [h1] at hsig_m_len; simp [sigma] at hsig_m_len
      · right; exact ⟨h1, Or.inr ⟨he_lt, by rw [List.getElem?_eq_getElem he_lt, h2]⟩⟩
      · exfalso; rw [h1] at hsig_m_len; simp [sigma] at hsig_m_len
      · left; exact ⟨h1, Or.inr ⟨he_lt, by rw [List.getElem?_eq_getElem he_lt, h2]⟩⟩
  rcases hmid_cases with ⟨hbe, honeB⟩ | ⟨hal, honeA⟩
  · have hbase := sigma_square_base_case (hk := hk) (T' := T') false hm_lt he_le ha_lt
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact (by rw [List.getElem?_eq_getElem hm_lt, hbe] : z_prev[m_idx]? = some (.beta ⟨k - 1, by omega⟩)))
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hu_eq)
      (fun h => by simp only [Bool.false_eq_true, ↓reduceIte]; simpa [List.getElem?_eq_getElem hm_lt, hbe] using hleft_ne h)
      (fun h => by simp only [Bool.false_eq_true, ↓reduceIte]; simpa [List.getElem?_eq_getElem hm_lt, hbe] using hright_ne h)
      (by simpa [Bool.false_eq_true] using honeB)
    dsimp only at hbase
    rcases hbase with ⟨hW_pre, hW_suf, hbM_eq, he_zf, hbM_B, hs1, hs2, hLF, hRF⟩
    set W₀ := sigmaList k hk1 ((z_prev.drop a_u).take (m_idx - a_u))
    set s_start := symPos k hk1 z_prev a_u
    have hbM_eq' : s_start + W₀.length = symPos k hk1 z_prev m_idx := hbM_eq
    have hqz_W₀ : q_z = (sigmaIter k hk1 0 (.B :: W₀)).length := by
      simp only [sigmaIter, List.length_cons]
      have h1 : (sigma k hk1 (z_prev[m_idx]'hm_lt)).length = 1 := by
        rw [hbe]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
      omega
    have hqz_val : q_z = W₀.length + 1 := by simp only [sigmaIter, List.length_cons] at hqz_W₀; exact hqz_W₀
    have hs_eq_a : s_start = symPos k hk1 z_prev a_u := rfl
    have hW₀_pos : 0 < W₀.length := by
      rcases hW_pre with ⟨rest, hrest⟩
      have hA_pos := (sigmaIter_A_first_last k hk1 k).1
      have hlen_w := congrArg List.length hrest; rw [List.length_append] at hlen_w
      change (sigmaIter k hk1 k [.A]).length + rest.length = W₀.length at hlen_w; omega
    refine ⟨0, Nat.zero_le _, false, W₀, s_start, ?_⟩
    simp only [Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, sigmaIter, List.length_take]
    have hs_le_z : s_start ≤ (sigmaList k hk1 (sigmaIter k hk1 T' [.A])).length := by
      change s_start ≤ z.length
      have : s_start ≤ symPos k hk1 z_prev m_idx := by omega
      have h2 : symPos k hk1 z_prev m_idx ≤ z.length := by
        rw [← symPos_last k hk1 z_prev]; exact (symPos_strictMono k hk1 z_prev hm_lt (le_refl _)).le
      omega
    rw [min_eq_left hs_le_z]
    exact ⟨hW_pre, hW_suf, by simpa [sigmaIter] using hqz_W₀, he_zf, hbM_B, hs1, hs2, hLF, hRF,
      by omega, by omega⟩
  · have hbase := sigma_square_base_case (hk := hk) (T' := T') true hm_lt he_le ha_lt
      (by simp only [↓reduceIte]; change (z_prev.map flipSym)[m_idx]? = _; rw [List.getElem?_map, List.getElem?_eq_getElem hm_lt, hal]; rfl)
      (by simp only [↓reduceIte]; change ((z_prev.map flipSym).drop a_u).take (m_idx - a_u) = ((z_prev.map flipSym).drop (m_idx + 1)).take (m_idx - a_u); rw [← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, hu_eq])
      (fun h heq => by
        apply hleft_ne h
        change (z_prev.map flipSym)[a_u - 1]? = _ at heq
        rw [List.getElem?_map] at heq
        cases hx : z_prev[a_u - 1]? with
        | none => rw [hx] at heq; simp at heq
        | some x =>
          rw [hx] at heq
          have hx_eq : x = .alpha ⟨k - 1, by omega⟩ := by
            cases x with
            | alpha j => simp [flipSym] at heq; rw [heq]
            | _ => simp [flipSym] at heq
          rw [List.getElem?_eq_getElem hm_lt, hal, hx_eq])
      (fun h heq => by
        apply hright_ne h
        change (z_prev.map flipSym)[m_idx + 1 + (m_idx - a_u)]? = _ at heq
        rw [List.getElem?_map] at heq
        cases hx : z_prev[m_idx + 1 + (m_idx - a_u)]? with
        | none => rw [hx] at heq; simp at heq
        | some x =>
          rw [hx] at heq
          have hx_eq : x = .alpha ⟨k - 1, by omega⟩ := by
            cases x with
            | alpha j => simp [flipSym] at heq; rw [heq]
            | _ => simp [flipSym] at heq
          rw [List.getElem?_eq_getElem hm_lt, hal, hx_eq])
      (by
        rcases honeA with ⟨ha0, hA⟩ | ⟨he_lt, hA⟩
        · left; refine ⟨ha0, ?_⟩; simp only [↓reduceIte]; change (z_prev.map flipSym)[a_u - 1]? = _; rw [List.getElem?_map, hA]; rfl
        · right; refine ⟨he_lt, ?_⟩; simp only [↓reduceIte]; change (z_prev.map flipSym)[m_idx + 1 + (m_idx - a_u)]? = _; rw [List.getElem?_map, hA]; rfl)
    dsimp only at hbase
    rcases hbase with ⟨hW_pre, hW_suf, hbM_eq, he_zf, hbM_B, hs1, hs2, hLF, hRF⟩
    simp only [↓reduceIte, List.length_map] at hW_pre hW_suf hbM_eq he_zf hbM_B hs1 hs2 hLF hRF
    set W₀ := sigmaList k hk1 (((z_prev.map flipSym).drop a_u).take (m_idx - a_u))
    set s_start := symPos k hk1 (z_prev.map flipSym) a_u
    have hs_eq : s_start = symPos k hk1 z_prev a_u := by
      unfold s_start symPos; rw [← List.map_take, sigmaList_map_flip, List.length_map]
    have hm_eq_s : symPos k hk1 (z_prev.map flipSym) m_idx = symPos k hk1 z_prev m_idx := by
      unfold symPos; rw [← List.map_take, sigmaList_map_flip, List.length_map]
    have hbM_eq' : s_start + W₀.length = symPos k hk1 z_prev m_idx := by
      rw [← hm_eq_s]; exact hbM_eq
    have hqz_W₀ : q_z = (sigmaIter k hk1 0 (.B :: W₀)).length := by
      simp only [sigmaIter, List.length_cons]
      have h1 : (sigma k hk1 (z_prev[m_idx]'hm_lt)).length = 1 := by
        rw [hal]; simp [sigma, show ¬ (k - 1 + 1 < k) by omega]
      omega
    have hqz_val : q_z = W₀.length + 1 := by simp only [sigmaIter, List.length_cons] at hqz_W₀; exact hqz_W₀
    have hW₀_pos : 0 < W₀.length := by
      rcases hW_pre with ⟨rest, hrest⟩
      have hA_pos := (sigmaIter_A_first_last k hk1 k).1
      have hlen_w := congrArg List.length hrest; rw [List.length_append] at hlen_w
      change (sigmaIter k hk1 k [.A]).length + rest.length = W₀.length at hlen_w; omega
    refine ⟨0, Nat.zero_le _, true, W₀, s_start, ?_⟩
    simp only [Nat.sub_zero, ↓reduceIte, sigmaIter, List.length_take, List.length_map]
    have hs_le_z : s_start ≤ (sigmaList k hk1 (sigmaIter k hk1 T' [.A])).length := by
      change s_start ≤ z.length
      have : s_start ≤ symPos k hk1 z_prev m_idx := by omega
      have h2 : symPos k hk1 z_prev m_idx ≤ z.length := by
        rw [← symPos_last k hk1 z_prev]; exact (symPos_strictMono k hk1 z_prev hm_lt (le_refl _)).le
      omega
    rw [min_eq_left hs_le_z]
    exact ⟨hW_pre, hW_suf, by simpa [sigmaIter] using hqz_W₀, he_zf, hbM_B, hs1, hs2, hLF, hRF,
      by omega, by omega⟩

/-- Descent-preparation helper for `sigma_square_structure`: when `p₂ - p₁ ≤ t_L + t_R - 1`,
    constructs the preimage start index `i₀'` with all descent invariants. -/
lemma sigma_square_desc_prep {k : ℕ} {hk : 2 ≤ k} {z_prev : List (Sym k)}
    {i₀ q_z p₁ p₂ t_L t_R : ℕ}
    (hp₁_lt_p₂ : p₁ < p₂) (htL_pos : 1 ≤ t_L) (htR_pos : 1 ≤ t_R) (htL_le : t_L ≤ p₁ + 1)
    (hdesc : p₂ - p₁ ≤ t_L + t_R - 1)
    (hi₀_lt_z : i₀ < (sigmaList k (by omega) z_prev).length)
    (htR_min : ∀ j, j < t_R → p₂ + j < z_prev.length ∧ z_prev[p₁ + j]? = z_prev[p₂ + j]?)
    (htL_min : ∀ j, 1 ≤ j → j < t_L → j ≤ p₁ ∧ z_prev[p₁ - j]? = z_prev[p₂ - j]?)
    (hshift_R : ∀ j, j ≤ t_R → symPos k (by omega) z_prev (p₂ + j) = symPos k (by omega) z_prev (p₁ + j) + q_z)
    (hshift_L : ∀ j, j < t_L → symPos k (by omega) z_prev (p₂ - j) = symPos k (by omega) z_prev (p₁ - j) + q_z)
    (hi₀_lb : symPos k (by omega) z_prev (p₁ + 1 - t_L) ≤ i₀ + 1)
    (hi₀_ub : i₀ + q_z ≤ symPos k (by omega) z_prev (p₁ + t_R) + 1) :
    let hk1 : 1 ≤ k := by omega
    let q' := p₂ - p₁
    ∃ (i₀' : ℕ) (hi₀'_bound : i₀' + 2 * q' ≤ z_prev.length),
      (z_prev.drop i₀').take q' = (z_prev.drop (i₀' + q')).take q' ∧
      symPos k hk1 z_prev (i₀' + q') = symPos k hk1 z_prev i₀' + q_z ∧
      symPos k hk1 z_prev i₀' ≤ i₀ + 1 ∧
      (i₀ < symPos k hk1 z_prev (i₀' + 1) ∨
        (i₀ = symPos k hk1 z_prev (i₀' + 1) ∧ (sigma k hk1 (z_prev[i₀']'(by omega))).length = 1)) := by
  have hk1 : 1 ≤ k := by omega
  set q' := p₂ - p₁
  rcases sigmaList_locate k hk1 z_prev hi₀_lt_z with ⟨p_s, hp_s, d_s, hd_s, hi₀_eq, _⟩
  obtain ⟨L_lo, hLlo_eq⟩ : ∃ x, x = p₁ + 1 - t_L := ⟨_, rfl⟩
  obtain ⟨L_hi, hLhi_eq⟩ : ∃ x, x = p₁ + t_R - q' := ⟨_, rfl⟩
  have hL_le : L_lo ≤ L_hi := by omega
  obtain ⟨i₀', hi₀'_lo, hi₀'_hi, hi₀'_eq⟩ :
      ∃ x, L_lo ≤ x ∧ x ≤ L_hi ∧ x = max L_lo (min p_s L_hi) :=
    ⟨max L_lo (min p_s L_hi), le_max_left _ _, max_le hL_le (min_le_right _ _), rfl⟩
  have hi₀'_bound : i₀' + 2 * q' ≤ z_prev.length := by
    have h1 := (htR_min (t_R - 1) (by omega)).1; omega
  have hsq_prev : (z_prev.drop i₀').take q' = (z_prev.drop (i₀' + q')).take q' := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have hj_lt : j < q' := by simp at hj1; omega
      apply getElem_of_getElem?_eq_some
      rw [List.getElem?_eq_getElem hj1, List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      by_cases hle_p1 : i₀' + j < p₁
      · have hg := (htL_min (p₁ - (i₀' + j)) (by omega) (by omega)).2
        rw [show p₁ - (p₁ - (i₀' + j)) = i₀' + j by omega,
            show p₂ - (p₁ - (i₀' + j)) = i₀' + q' + j by omega,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
        exact hg
      · have hg := (htR_min ((i₀' + j) - p₁) (by omega)).2
        rw [show p₁ + (i₀' + j - p₁) = i₀' + j by omega,
            show p₂ + (i₀' + j - p₁) = i₀' + q' + j by omega,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
        exact hg
  have hshift_i₀' : symPos k hk1 z_prev (i₀' + q') = symPos k hk1 z_prev i₀' + q_z := by
    by_cases hle_p1 : i₀' < p₁
    · have h1 := hshift_L (p₁ - i₀') (by omega)
      rw [show p₂ - (p₁ - i₀') = i₀' + q' by omega, show p₁ - (p₁ - i₀') = i₀' by omega] at h1
      exact h1
    · have h1 := hshift_R (i₀' - p₁) (by omega)
      rw [show p₂ + (i₀' - p₁) = i₀' + q' by omega, show p₁ + (i₀' - p₁) = i₀' by omega] at h1
      exact h1
  have hsym_lo : symPos k hk1 z_prev i₀' ≤ i₀ + 1 := by
    by_cases hc : p_s < L_lo
    · have : i₀' = L_lo := by omega
      rw [this, hLlo_eq]; exact hi₀_lb
    · have hle_ps : i₀' ≤ p_s := by omega
      have hbp : symPos k hk1 z_prev i₀' ≤ symPos k hk1 z_prev p_s := by
        rcases eq_or_lt_of_le hle_ps with rfl | hlt
        · exact le_refl _
        · exact (symPos_strictMono k hk1 z_prev hlt (by omega)).le
      omega
  have hsym_hi : i₀ < symPos k hk1 z_prev (i₀' + 1) ∨
      (i₀ = symPos k hk1 z_prev (i₀' + 1) ∧ (sigma k hk1 (z_prev[i₀']'(by omega))).length = 1) := by
    by_cases hc : p_s ≤ L_hi
    · left
      have hps_le : p_s ≤ i₀' := by omega
      have hstep := symPos_succ k hk1 hp_s
      have hbp : symPos k hk1 z_prev (p_s + 1) ≤ symPos k hk1 z_prev (i₀' + 1) := by
        rcases eq_or_lt_of_le (show p_s + 1 ≤ i₀' + 1 by omega) with he | hlt
        · rw [he]
        · exact (symPos_strictMono k hk1 z_prev hlt (by omega)).le
      omega
    · have hi'_eq : i₀' = L_hi := by omega
      have hsh_hi : symPos k hk1 z_prev (p₁ + t_R) = symPos k hk1 z_prev L_hi + q_z := by
        have := hshift_i₀'; rw [hi'_eq, show L_hi + q' = p₁ + t_R by omega] at this; exact this
      have hi₀_le : i₀ ≤ symPos k hk1 z_prev i₀' + 1 := by rw [hi'_eq]; omega
      have hstep := symPos_succ k hk1 (z := z_prev) (t := i₀') (by omega)
      have hpos_s := sigma_length_pos k hk1 (z_prev[i₀']'(by omega))
      by_cases h1 : (sigma k hk1 (z_prev[i₀']'(by omega))).length = 1
      · rcases lt_or_eq_of_le (show i₀ ≤ symPos k hk1 z_prev (i₀' + 1) by omega) with hlt | heq'
        · exact Or.inl hlt
        · exact Or.inr ⟨heq', h1⟩
      · left; omega
  exact ⟨i₀', hi₀'_bound, hsq_prev, hshift_i₀', hsym_lo, hsym_hi⟩

/-- **Lemma 2 (`sigma_square_structure` — Orbit-Free Symbolic Square Descent):**
    Every symbolic square `(z.drop i₀).take q_z = (z.drop (i₀ + q_z)).take q_z` (`q_z ≥ 1`)
    in `z = sigmaIter k hk T [.A]` arises as a `σ_k^n`-iterate of a base `W₀ B W₀` (up to `flipSym`)
    where `sigmaIter k hk k [.A]` is both a prefix and a suffix of `W₀`, with clean left/right flanks
    and `p_S < i₀ + q_z ∧ i₀ < p_S + (sigmaIter k hk n W₀).length`. -/
theorem sigma_square_structure (k : ℕ) (hk : 2 ≤ k) :
    ∀ T (i₀ q_z : ℕ), 1 ≤ q_z → i₀ + 2 * q_z ≤ (sigmaIter k (by omega) T [.A]).length →
      ((sigmaIter k (by omega) T [.A]).drop i₀).take q_z =
        ((sigmaIter k (by omega) T [.A]).drop (i₀ + q_z)).take q_z →
      ∃ (n : ℕ) (hn : n ≤ T) (s_flip : Bool) (W₀ : List (Sym k)) (s_start : ℕ),
        let hk1 : 1 ≤ k := by omega
        let z_base := if s_flip then (sigmaIter k hk1 (T - n) [.A]).map flipSym
                      else sigmaIter k hk1 (T - n) [.A]
        let b_M := s_start + W₀.length
        let e_end := b_M + 1 + W₀.length
        let p_S := (sigmaIter k hk1 n (z_base.take s_start)).length
        sigmaIter k hk1 k [.A] <+: W₀ ∧
        sigmaIter k hk1 k [.A] <:+ W₀ ∧
        q_z = (sigmaIter k hk1 n (.B :: W₀)).length ∧
        e_end ≤ z_base.length ∧
        z_base[b_M]? = some .B ∧
        (z_base.drop s_start).take W₀.length = W₀ ∧
        (z_base.drop (b_M + 1)).take W₀.length = W₀ ∧
        LeftFlankOK k hk1 z_base s_start ∧
        RightFlankOK k hk1 z_base e_end ∧
        p_S < i₀ + q_z ∧ i₀ < p_S + (sigmaIter k hk1 n W₀).length := by
  have hk1 : 1 ≤ k := by omega
  intro T
  induction T with
  | zero =>
    intro i₀ q_z hq1 hle _; simp [sigmaIter] at hle; omega
  | succ T' ih =>
    intro i₀ q_z hq1 hle hsq
    set z_prev := sigmaIter k hk1 T' [.A]
    set z := sigmaList k hk1 z_prev
    change i₀ + 2 * q_z ≤ z.length at hle
    change (z.drop i₀).take q_z = (z.drop (i₀ + q_z)).take q_z at hsq
    have hz_prev : ValidZ k hk1 z_prev := validZ_sigmaIter T' (validZ_singleton_A k hk1)
    have hz : ValidZ k hk1 z := validZ_sigmaList hz_prev
    have hsq_get : ∀ j, j < q_z → z[i₀ + j]? = z[i₀ + q_z + j]? := by
      intro j hj
      have := congrArg (fun l => l[j]?) hsq
      rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_drop] at this
      exact this
    have hq2 : 2 ≤ q_z := by
      by_contra hlt
      have hq_eq : q_z = 1 := by omega
      subst hq_eq
      have h0 := hsq_get 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h0
      exact validZ_no_adj_eq hz (by omega) (Option.some.inj h0)
    rcases sigmaList_four_has_zero hz_prev (i := i₀) (by change i₀ + 3 < z.length; omega) with ⟨j_z, hj1, hj2, hzz⟩
    obtain ⟨i₁, hi₁_lo, hi₁_hi, hi₁_sym⟩ : ∃ i₁, i₀ ≤ i₁ ∧ i₁ < i₀ + q_z ∧
        (z[i₁]? = some (.beta ⟨0, hk1⟩) ∨ z[i₁]? = some (.alpha ⟨0, hk1⟩)) := by
      by_cases hlt : j_z < i₀ + q_z
      · exact ⟨j_z, hj1, hlt, hzz⟩
      · refine ⟨j_z - q_z, by omega, by omega, ?_⟩
        have hget := hsq_get (j_z - q_z - i₀) (by omega)
        rw [show i₀ + (j_z - q_z - i₀) = j_z - q_z by omega,
            show i₀ + q_z + (j_z - q_z - i₀) = j_z by omega] at hget
        rw [hget]; exact hzz
    have hloc_zero : ∀ idx, idx < z.length →
        (z[idx]? = some (.beta ⟨0, hk1⟩) ∨ z[idx]? = some (.alpha ⟨0, hk1⟩)) →
        ∃ (p : ℕ) (hp : p < z_prev.length), idx = symPos k hk1 z_prev p + 1 ∧
          (z_prev[p]'hp = .A ∧ z[idx]? = some (.beta ⟨0, hk1⟩) ∨
           z_prev[p]'hp = .B ∧ z[idx]? = some (.alpha ⟨0, hk1⟩)) := by
      intro idx hidx hsym
      rcases sigmaList_locate k hk1 z_prev hidx with ⟨p, hp, d, hd, rfl, hg⟩
      rw [hg] at hsym
      cases hzp : z_prev[p]'hp with
      | A =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd hsym
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at hsym
        · exact ⟨p, hp, rfl, Or.inl ⟨hzp, by rw [hg]; simp [hzp, sigma]⟩⟩
        · simp at hsym
      | B =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd hsym
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at hsym
        · exact ⟨p, hp, rfl, Or.inr ⟨hzp, by rw [hg]; simp [hzp, sigma]⟩⟩
        · simp at hsym
      | beta j =>
        exfalso
        have hd0 : d = 0 := by simp only [hzp, sigma] at hd; split_ifs at hd <;> simp at hd <;> omega
        subst hd0; simp only [hzp, sigma] at hsym
        split_ifs at hsym with hlt
        · simp at hsym
        · simp at hsym
      | alpha j =>
        exfalso
        have hd0 : d = 0 := by simp only [hzp, sigma] at hd; split_ifs at hd <;> simp at hd <;> omega
        subst hd0; simp only [hzp, sigma] at hsym
        split_ifs at hsym with hlt
        · simp at hsym
        · simp at hsym
    rcases hloc_zero i₁ (by omega) hi₁_sym with ⟨p₁, hp₁, hi₁_pos, hAB1⟩
    have hi₂_eq : z[i₁ + q_z]? = z[i₁]? := by
      have := hsq_get (i₁ - i₀) (by omega)
      rw [show i₀ + (i₁ - i₀) = i₁ by omega, show i₀ + q_z + (i₁ - i₀) = i₁ + q_z by omega] at this
      exact this.symm
    rcases hloc_zero (i₁ + q_z) (by omega) (hi₂_eq ▸ hi₁_sym) with ⟨p₂, hp₂, hi₂_pos, hAB2⟩
    have hp₁_lt_p₂ : p₁ < p₂ := by
      by_contra hge
      have hle' : symPos k hk1 z_prev p₂ ≤ symPos k hk1 z_prev p₁ := by
        rcases eq_or_lt_of_le (show p₂ ≤ p₁ by omega) with rfl | hlt
        · exact le_refl _
        · exact (symPos_strictMono k hk1 z_prev hlt (by omega)).le
      omega
    have hzp_eq : z_prev[p₁]'hp₁ = z_prev[p₂]'hp₂ := by
      rw [hi₂_eq] at hAB2
      rcases hAB1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hAB2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · rw [h1, h2]
      · rw [h1'] at h2'; simp at h2'
      · rw [h1'] at h2'; simp at h2'
      · rw [h1, h2]
    set q' := p₂ - p₁
    have hq'1 : 1 ≤ q' := by omega
    have hqz_eq : q_z = symPos k hk1 z_prev p₂ - symPos k hk1 z_prev p₁ := by omega
    classical
    have hex_R : ∃ t, 1 ≤ t ∧ (z_prev.length ≤ p₂ + t ∨ z_prev[p₁ + t]? ≠ z_prev[p₂ + t]?) :=
      ⟨z_prev.length - p₂, by omega, Or.inl (by omega)⟩
    obtain ⟨t_R, htR_pos, htR_spec2, htR_min⟩ :
        ∃ t_R, 1 ≤ t_R ∧ (z_prev.length ≤ p₂ + t_R ∨ z_prev[p₁ + t_R]? ≠ z_prev[p₂ + t_R]?) ∧
          (∀ j, j < t_R → p₂ + j < z_prev.length ∧ z_prev[p₁ + j]? = z_prev[p₂ + j]?) := by
      refine ⟨Nat.find hex_R, (Nat.find_spec hex_R).1, (Nat.find_spec hex_R).2, ?_⟩
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨hp₂, by rw [Nat.add_zero, Nat.add_zero, List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂, hzp_eq]⟩
      · have hnot := Nat.find_min hex_R hj; push Not at hnot; exact hnot (by omega)
    have hex_L : ∃ t, 1 ≤ t ∧ (p₁ < t ∨ z_prev[p₁ - t]? ≠ z_prev[p₂ - t]?) :=
      ⟨p₁ + 1, by omega, Or.inl (by omega)⟩
    obtain ⟨t_L, htL_pos, htL_spec2, htL_min⟩ :
        ∃ t_L, 1 ≤ t_L ∧ (p₁ < t_L ∨ z_prev[p₁ - t_L]? ≠ z_prev[p₂ - t_L]?) ∧
          (∀ j, 1 ≤ j → j < t_L → j ≤ p₁ ∧ z_prev[p₁ - j]? = z_prev[p₂ - j]?) := by
      refine ⟨Nat.find hex_L, (Nat.find_spec hex_L).1, (Nat.find_spec hex_L).2, ?_⟩
      intro j hj1 hj
      have hnot := Nat.find_min hex_L hj; push Not at hnot; exact hnot hj1
    have htL_le : t_L ≤ p₁ + 1 := by
      by_contra hgt
      have := (htL_min (p₁ + 1) (by omega) (by omega)).1; omega
    have hshift_R : ∀ j, j ≤ t_R → symPos k hk1 z_prev (p₂ + j) = symPos k hk1 z_prev (p₁ + j) + q_z := by
      intro j
      induction j with
      | zero => intro _; simp; omega
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        rcases htR_min m (by omega) with ⟨hpm2, hgetm⟩
        have hpm1 : p₁ + m < z_prev.length := by omega
        rw [List.getElem?_eq_getElem hpm1, List.getElem?_eq_getElem hpm2] at hgetm
        rw [show p₂ + (m + 1) = (p₂ + m) + 1 by omega, show p₁ + (m + 1) = (p₁ + m) + 1 by omega,
            symPos_succ k hk1 hpm2, symPos_succ k hk1 hpm1, Option.some.inj hgetm]
        omega
    have hshift_L : ∀ j, j < t_L → symPos k hk1 z_prev (p₂ - j) = symPos k hk1 z_prev (p₁ - j) + q_z := by
      intro j
      induction j with
      | zero => intro _; simp; omega
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        rcases htL_min (m + 1) (by omega) hm with ⟨hle1, hgetm⟩
        have hpm1 : p₁ - (m + 1) < z_prev.length := by omega
        have hpm2 : p₂ - (m + 1) < z_prev.length := by omega
        rw [List.getElem?_eq_getElem hpm1, List.getElem?_eq_getElem hpm2] at hgetm
        have hs1 := symPos_succ k hk1 hpm1
        have hs2 := symPos_succ k hk1 hpm2
        rw [show p₁ - (m + 1) + 1 = p₁ - m by omega] at hs1
        rw [show p₂ - (m + 1) + 1 = p₂ - m by omega] at hs2
        rw [Option.some.inj hgetm] at hs1
        omega
    have hi₀_lb : symPos k hk1 z_prev (p₁ + 1 - t_L) ≤ i₀ + 1 := by
      by_cases hlt_p1 : p₁ < t_L
      · have : p₁ + 1 - t_L = 0 := by omega
        rw [this, symPos_zero]; omega
      · have hne_L : z_prev[p₁ - t_L]? ≠ z_prev[p₂ - t_L]? := htL_spec2.resolve_left hlt_p1
        have ha : p₁ - t_L < z_prev.length := by omega
        have hb : p₂ - t_L < z_prev.length := by omega
        have hne_ab : z_prev[p₁ - t_L]'ha ≠ z_prev[p₂ - t_L]'hb := by
          intro heq; apply hne_L; rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, heq]
        have hmis := (sigmaList_mismatch_bounds hz_prev ha hb hne_ab).2
        have hsh := hshift_L (t_L - 1) (by omega)
        rw [show p₁ - t_L + 1 = p₁ + 1 - t_L by omega, show p₂ - t_L + 1 = p₂ - (t_L - 1) by omega] at hmis
        rw [show p₁ - (t_L - 1) = p₁ + 1 - t_L by omega] at hsh
        by_contra hgt'
        have hbp : symPos k hk1 z_prev (p₁ + 1 - t_L) ≤ symPos k hk1 z_prev p₁ := by
          rcases eq_or_lt_of_le (show p₁ + 1 - t_L ≤ p₁ by omega) with he | hlt'
          · rw [he]
          · exact (symPos_strictMono k hk1 z_prev hlt' (by omega)).le
        have heq1 : z[symPos k hk1 z_prev (p₁ + 1 - t_L) - 1]? = z[symPos k hk1 z_prev (p₂ - (t_L - 1)) - 1]? := by
          have hg := hsq_get (symPos k hk1 z_prev (p₁ + 1 - t_L) - 1 - i₀) (by omega)
          rw [show i₀ + (symPos k hk1 z_prev (p₁ + 1 - t_L) - 1 - i₀) = symPos k hk1 z_prev (p₁ + 1 - t_L) - 1 by omega,
              show i₀ + q_z + (symPos k hk1 z_prev (p₁ + 1 - t_L) - 1 - i₀) = symPos k hk1 z_prev (p₂ - (t_L - 1)) - 1 by omega] at hg
          exact hg
        have heq2 : z[symPos k hk1 z_prev (p₁ + 1 - t_L) - 2]? = z[symPos k hk1 z_prev (p₂ - (t_L - 1)) - 2]? := by
          have hg := hsq_get (symPos k hk1 z_prev (p₁ + 1 - t_L) - 2 - i₀) (by omega)
          rw [show i₀ + (symPos k hk1 z_prev (p₁ + 1 - t_L) - 2 - i₀) = symPos k hk1 z_prev (p₁ + 1 - t_L) - 2 by omega,
              show i₀ + q_z + (symPos k hk1 z_prev (p₁ + 1 - t_L) - 2 - i₀) = symPos k hk1 z_prev (p₂ - (t_L - 1)) - 2 by omega] at hg
          exact hg
        rcases hmis with hne1 | hlt2 | hlt2' | hne2
        · exact hne1 heq1
        · omega
        · omega
        · exact hne2 heq2
    have hi₀_ub : i₀ + q_z ≤ symPos k hk1 z_prev (p₁ + t_R) + 1 := by
      by_cases hge_len : z_prev.length ≤ p₂ + t_R
      · have hsh := hshift_R t_R (le_refl _)
        have hlast : symPos k hk1 z_prev (p₂ + t_R) = z.length := by
          unfold symPos; rw [List.take_of_length_le hge_len]
        omega
      · have hne_R : z_prev[p₁ + t_R]? ≠ z_prev[p₂ + t_R]? := by
          rcases htR_spec2 with h1 | h2
          · exact absurd h1 hge_len
          · exact h2
        have hb : p₂ + t_R < z_prev.length := by omega
        have ha : p₁ + t_R < z_prev.length := by omega
        have hne_ab : z_prev[p₁ + t_R]'ha ≠ z_prev[p₂ + t_R]'hb := by
          intro heq; apply hne_R; rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, heq]
        have hmis := (sigmaList_mismatch_bounds hz_prev ha hb hne_ab).1
        have hsh := hshift_R t_R (le_refl _)
        by_contra hgt'
        have hbp_ge : symPos k hk1 z_prev p₁ + 1 < symPos k hk1 z_prev (p₁ + t_R) := by
          have hs := symPos_succ k hk1 hp₁
          have hlen3 : (sigma k hk1 (z_prev[p₁]'hp₁)).length = 3 := by
            rcases hAB1 with ⟨hA, _⟩ | ⟨hB, _⟩
            · simp [hA, sigma]
            · simp [hB, sigma]
          have hle_R : symPos k hk1 z_prev (p₁ + 1) ≤ symPos k hk1 z_prev (p₁ + t_R) := by
            rcases eq_or_lt_of_le (show p₁ + 1 ≤ p₁ + t_R by omega) with he | hlt'
            · rw [he]
            · exact (symPos_strictMono k hk1 z_prev hlt' (by omega)).le
          omega
        have heq0 : z[symPos k hk1 z_prev (p₁ + t_R)]? = z[symPos k hk1 z_prev (p₂ + t_R)]? := by
          have hg := hsq_get (symPos k hk1 z_prev (p₁ + t_R) - i₀) (by omega)
          rw [show i₀ + (symPos k hk1 z_prev (p₁ + t_R) - i₀) = symPos k hk1 z_prev (p₁ + t_R) by omega,
              show i₀ + q_z + (symPos k hk1 z_prev (p₁ + t_R) - i₀) = symPos k hk1 z_prev (p₂ + t_R) by omega] at hg
          exact hg
        have heq1 : z[symPos k hk1 z_prev (p₁ + t_R) + 1]? = z[symPos k hk1 z_prev (p₂ + t_R) + 1]? := by
          have hg := hsq_get (symPos k hk1 z_prev (p₁ + t_R) + 1 - i₀) (by omega)
          rw [show i₀ + (symPos k hk1 z_prev (p₁ + t_R) + 1 - i₀) = symPos k hk1 z_prev (p₁ + t_R) + 1 by omega,
              show i₀ + q_z + (symPos k hk1 z_prev (p₁ + t_R) + 1 - i₀) = symPos k hk1 z_prev (p₂ + t_R) + 1 by omega] at hg
          exact hg
        rcases hmis with hne0 | hne1
        · exact hne0 heq0
        · exact hne1 heq1
    -- Step 4: Inductive step vs base case!
    by_cases hdesc : q' ≤ t_L + t_R - 1
    · rcases sigma_square_desc_prep (hk := hk) hp₁_lt_p₂ htL_pos htR_pos htL_le hdesc
        (by change i₀ < z.length; omega)
        htR_min htL_min hshift_R hshift_L hi₀_lb hi₀_ub with
        ⟨i₀', hi₀'_bound, hsq_prev, hshift_i₀', hsym_lo, hsym_hi⟩
      rcases ih i₀' q' hq'1 hi₀'_bound hsq_prev with
        ⟨n', hn', s_flip, W₀, s_start, hW_pre, hW_suf, hq'_len, he_le, hbM_B,
         hslice1, hslice2, hleft_fl, hright_fl, hpS'_lt, hi₀'_lt⟩
      rcases sigma_square_ind_step (hk := hk) hq'1 hi₀'_bound hsq_prev hshift_i₀' hsym_lo hsym_hi
        hn' s_flip W₀ s_start hW_pre hW_suf hq'_len he_le hbM_B hslice1 hslice2 hpS'_lt hi₀'_lt with
        ⟨hqz_eq_n1, hpos7_1, hpos7_2⟩
      refine ⟨n' + 1, by omega, s_flip, W₀, s_start, ?_⟩
      have hsub_eq : T' + 1 - (n' + 1) = T' - n' := by omega
      dsimp only
      rw [hsub_eq]
      exact ⟨hW_pre, hW_suf, hqz_eq_n1, he_le, hbM_B, hslice1, hslice2, hleft_fl, hright_fl, hpos7_1, hpos7_2⟩
    · -- Base case (`n = 0`): `t_L + t_R - 1 < q'`, delegate to `sigma_square_base_branch`!
      exact sigma_square_base_branch (hk := hk) hp₁ hp₂ hp₁_lt_p₂ htL_pos htR_pos hdesc hle hqz_eq
        (by change i₀ ≤ symPos k hk1 z_prev p₁ + 1; omega)
        (by change symPos k hk1 z_prev p₁ + 1 < i₀ + q_z; omega)
        hsq_get htR_spec2 htR_min htL_spec2 htL_min hshift_R hshift_L hi₀_lb hi₀_ub

end RichWordsOddDisproof
