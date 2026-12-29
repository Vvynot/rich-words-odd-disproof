import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Infinite Disproof of the Dvořáková–Mol–Pelantová Repetition Threshold Conjecture
# for All Odd Alphabets `d = 2r + 1 ≥ 5`

This module formalizes the complete, self-contained disproof of Conjecture 1.1 of
Dvořáková, Mol, and Pelantová (`arXiv:2611.13676`, Nov 2026) for every odd alphabet size
`d = 2r + 1 ≥ 5` (`r ≥ 2`):

* **Section 1:** Standard combinatorics on words definitions (`IsPal`, `palFactors`, `IsRich`,
  `HasUniPalSuffix`, `IsInfRich`, `HasPeriod`, `OverlapFree`, `AvoidsExpGt`), the Droubay–Justin–
  Pirillo equivalence `isRich_iff_hasUniPalSuffix`, factor closure `IsRich.of_infix`, and the
  palindromic-closure preservation theorem `IsRich.palClosure`.
* **Section 2 (Lemma 5):** Existence and uniqueness of the real root `λ > 2` of
  `x^(2r+1) - 2 x^(2r) - 1 = 0`, and the strict inequality
  `2 + 6 / (7 * 4^r - 10) < 1 + 1 / (3 - λ)` for all `r ≥ 2`.
* **Section 3 (Lemma 1):** Inductive family `B r`, `A r`, `R r` (`r ≥ 2`), exact length
  `6 * (R r).length = 7 * 4^r - 16`, palindrome, richness, `2^+`-freeness (`OverlapFree`),
  and exact characterization of all `2r` nonempty palindromic prefixes of `R r`.
* **Section 4:** The primitive palindromic morphism `σ_k`, block coding `π_d`, recursive words
  `M r n` and `F r n`, exact morphism identity `π_d (σ_k^t A) ++ [0, 0] = F r (k + t)`,
  and the explicit infinite `(2r + 1)`-ary word `w_odd r`.
* **Section 5 (Lemma 2):** Structural invariants, 1-synchronization, and exact repetition
  classification in `σ_k^t(A)`.
* **Section 6 (Lemma 3):** Richness of `F r n` for all `n` and `IsInfRich (w_odd r)`.
* **Section 7 (Lemma 4 & Main Theorem):** Exact critical exponent bound
  `AvoidsExpGt (w_odd r) (2 * (R r).length + 3) ((R r).length + 1)` and the main theorem
  `rich_words_odd_disproof`.
-/

namespace RichWordsOddDisproof

/-! ## Section 1: Combinatorics on Words & Richness Foundations -/

/-- A finite word `u` is a palindrome iff `u.reverse = u`. -/
def IsPal {α : Type*} (u : List α) : Prop :=
  u.reverse = u

instance {α : Type*} [DecidableEq α] (u : List α) : Decidable (IsPal u) :=
  inferInstanceAs (Decidable (u.reverse = u))

lemma isPal_nil {α : Type*} : IsPal ([] : List α) := rfl

lemma isPal_singleton {α : Type*} (a : α) : IsPal [a] := rfl

lemma isPal_reverse {α : Type*} {u : List α} (h : IsPal u) : IsPal u.reverse := by
  unfold IsPal at *; simp [h]

lemma isPal_append_reverse {α : Type*} (u v : List α) (hv : IsPal v) :
    IsPal (u ++ v ++ u.reverse) := by
  unfold IsPal at *
  simp [List.reverse_append, hv, List.append_assoc]

lemma isPal_map {α β : Type*} (f : α → β) {u : List α} (h : IsPal u) :
    IsPal (u.map f) := by
  unfold IsPal at *
  rw [← List.map_reverse, h]

/-- All sublists (contiguous factors) of `w`, as a `List`. -/
def factorsList {α : Type*} (w : List α) : List (List α) :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length - i + 1)).map fun m => (w.drop i).take m

lemma mem_factorsList_iff {α : Type*} {w u : List α} :
    u ∈ factorsList w ↔ u <:+: w := by
  constructor
  · intro h
    simp only [factorsList, List.mem_flatMap, List.mem_range, List.mem_map] at h
    rcases h with ⟨i, hi, m, hm, rfl⟩
    refine ⟨w.take i, w.drop (i + m), ?_⟩
    have h1 : w.take i ++ (w.drop i).take m = w.take (i + m) := by
      rw [List.take_add]
    rw [h1, List.take_append_drop]
  · rintro ⟨s, t, rfl⟩
    simp only [factorsList, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s.length, by simp, u.length, by simp, ?_⟩
    simp

/-- The finite set of all palindromic factors of `w` (including the empty word `[]`). -/
def palFactors {α : Type*} [DecidableEq α] (w : List α) : Finset (List α) :=
  (factorsList w).toFinset.filter (fun u => u.reverse = u)

lemma mem_palFactors {α : Type*} [DecidableEq α] {w u : List α} :
    u ∈ palFactors w ↔ u <:+: w ∧ IsPal u := by
  simp [palFactors, mem_factorsList_iff, IsPal]

lemma nil_mem_palFactors {α : Type*} [DecidableEq α] (w : List α) :
    [] ∈ palFactors w := by
  rw [mem_palFactors]
  exact ⟨List.nil_infix, rfl⟩

lemma palFactors_nil {α : Type*} [DecidableEq α] :
    palFactors ([] : List α) = {[]} := by
  ext u
  simp only [mem_palFactors, Finset.mem_singleton, List.infix_nil, IsPal]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, rfl⟩

lemma palFactors_reverse {α : Type*} [DecidableEq α] (w : List α) :
    palFactors w.reverse = palFactors w := by
  ext u
  simp only [mem_palFactors]
  constructor
  · rintro ⟨⟨s, t, hst⟩, hu⟩
    unfold IsPal at hu
    refine ⟨⟨t.reverse, s.reverse, ?_⟩, hu⟩
    have h := congrArg List.reverse hst
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at h
    rw [hu] at h
    simpa [List.append_assoc] using h
  · rintro ⟨⟨s, t, hst⟩, hu⟩
    unfold IsPal at hu
    refine ⟨⟨t.reverse, s.reverse, ?_⟩, hu⟩
    have h := congrArg List.reverse hst
    simp only [List.reverse_append, List.append_assoc] at h
    rw [hu] at h
    simpa [List.append_assoc] using h

/-- A finite word `w` is rich iff it contains `|w| + 1` distinct palindromic factors. -/
def IsRich {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  (palFactors w).card = w.length + 1

/-- Equivalent characterization (Droubay–Justin–Pirillo 2001): every nonempty prefix of `w`
    has a nonempty palindromic suffix that does not occur earlier in that prefix. -/
def HasUniPalSuffix {α : Type*} (w : List α) : Prop :=
  ∀ n, 1 ≤ n → n ≤ w.length →
    ∃ s, s ≠ [] ∧ IsPal s ∧ s <:+ w.take n ∧ ¬ (s <:+: (w.take n).dropLast)

lemma infix_append_singleton_iff {α : Type*} {u w : List α} {a : α} :
    u <:+: w ++ [a] ↔ u <:+: w ∨ u <:+ w ++ [a] := by
  constructor
  · rintro ⟨s, t, hst⟩
    cases hrev : t.reverse with
    | nil =>
      have ht : t = [] := by simpa using congrArg List.reverse hrev
      subst ht
      right
      exact ⟨s, by simpa using hst⟩
    | cons b t' =>
      have ht : t = t'.reverse ++ [b] := by
        simpa using congrArg List.reverse hrev
      subst ht
      left
      have hst' : (s ++ u ++ t'.reverse) ++ [b] = w ++ [a] := by
        simpa [List.append_assoc] using hst
      have h1 := List.append_inj_left' hst' rfl
      exact ⟨s, t'.reverse, h1⟩
  · rintro (⟨s, t, rfl⟩ | ⟨s, h⟩)
    · exact ⟨s, t ++ [a], by simp [List.append_assoc]⟩
    · exact ⟨s, [], by simpa using h⟩

/-- Any shorter palindromic suffix of a palindrome `s₂` occurs inside `s₂.dropLast`. -/
lemma pal_suffix_infix_dropLast {α : Type*} {s₁ s₂ : List α}
    (h1 : IsPal s₁) (h2 : IsPal s₂) (hsuf : s₁ <:+ s₂) (hlt : s₁.length < s₂.length) :
    s₁ <:+: s₂.dropLast := by
  unfold IsPal at h1 h2
  rcases hsuf with ⟨p, hp⟩
  have hrev := congrArg List.reverse hp
  rw [List.reverse_append, h1, h2] at hrev
  have hp_ne : p ≠ [] := by
    intro h
    subst h
    simp only [List.nil_append] at hp
    rw [hp] at hlt
    exact lt_irrefl _ hlt
  have hprev_ne : p.reverse ≠ [] := by simpa using hp_ne
  refine ⟨[], p.reverse.dropLast, ?_⟩
  rw [List.nil_append, ← hrev, List.dropLast_append_of_ne_nil hprev_ne]

/-- If `s₁, s₂` are two palindromic suffixes of `w ++ [a]` not occurring in `w`, then `s₁ = s₂`. -/
lemma eq_of_new_pal_suffix {α : Type*} {w s₁ s₂ : List α} {a : α}
    (h1p : IsPal s₁) (h2p : IsPal s₂)
    (h1s : s₁ <:+ w ++ [a]) (h2s : s₂ <:+ w ++ [a])
    (h1n : ¬ (s₁ <:+: w)) (h2n : ¬ (s₂ <:+: w)) :
    s₁ = s₂ := by
  have hdrop : ∀ s : List α, s <:+ w ++ [a] → s.dropLast <:+: w := by
    intro s ⟨p, hp⟩
    by_cases hs : s = []
    · subst hs; exact List.nil_infix
    · have hdl := congrArg List.dropLast hp
      rw [List.dropLast_append_of_ne_nil hs, List.dropLast_concat] at hdl
      exact ⟨p, [], by simpa using hdl⟩
  rcases lt_trichotomy s₁.length s₂.length with hlt | heq | hgt
  · exfalso
    have hsuf12 : s₁ <:+ s₂ := by
      rcases h1s with ⟨p₁, hp₁⟩
      rcases h2s with ⟨p₂, hp₂⟩
      have heq' : p₁ ++ s₁ = p₂ ++ s₂ := hp₁.trans hp₂.symm
      have hle : p₂.length ≤ p₁.length := by
        have := congrArg List.length heq'
        simp only [List.length_append] at this
        omega
      refine ⟨p₁.drop p₂.length, ?_⟩
      have htake : p₁.take p₂.length = p₂ := by
        have h := congrArg (List.take p₂.length) heq'
        rw [List.take_append_of_le_length hle, List.take_left] at h
        exact h
      have hdrop' := congrArg (List.drop p₂.length) heq'
      rw [List.drop_append_of_le_length hle, List.drop_left] at hdrop'
      exact hdrop'
    have h1in2 : s₁ <:+: s₂.dropLast := pal_suffix_infix_dropLast h1p h2p hsuf12 hlt
    exact h1n (h1in2.trans (hdrop s₂ h2s))
  · rcases h1s with ⟨p₁, hp₁⟩
    rcases h2s with ⟨p₂, hp₂⟩
    have heq' : p₁ ++ s₁ = p₂ ++ s₂ := hp₁.trans hp₂.symm
    have hlen : p₁.length = p₂.length := by
      have := congrArg List.length heq'
      simp only [List.length_append] at this
      omega
    exact (List.append_inj heq' hlen).2
  · exfalso
    have hsuf21 : s₂ <:+ s₁ := by
      rcases h1s with ⟨p₁, hp₁⟩
      rcases h2s with ⟨p₂, hp₂⟩
      have heq' : p₂ ++ s₂ = p₁ ++ s₁ := hp₂.trans hp₁.symm
      have hle : p₁.length ≤ p₂.length := by
        have := congrArg List.length heq'
        simp only [List.length_append] at this
        omega
      refine ⟨p₂.drop p₁.length, ?_⟩
      have hdrop' := congrArg (List.drop p₁.length) heq'
      rw [List.drop_append_of_le_length hle, List.drop_left] at hdrop'
      exact hdrop'
    have h2in1 : s₂ <:+: s₁.dropLast := pal_suffix_infix_dropLast h2p h1p hsuf21 hgt
    exact h2n (h2in1.trans (hdrop s₁ h1s))

lemma palFactors_subset_append_singleton {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    palFactors w ⊆ palFactors (w ++ [a]) := by
  intro u hu
  rw [mem_palFactors] at hu ⊢
  exact ⟨hu.1.trans ⟨[], [a], by simp⟩, hu.2⟩

lemma card_palFactors_sdiff_le_one {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (palFactors (w ++ [a]) \ palFactors w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s₁ hs₁ s₂ hs₂
  simp only [Finset.mem_sdiff, mem_palFactors, not_and] at hs₁ hs₂
  have h1n : ¬ (s₁ <:+: w) := fun h => hs₁.2 h hs₁.1.2
  have h2n : ¬ (s₂ <:+: w) := fun h => hs₂.2 h hs₂.1.2
  have h1s : s₁ <:+ w ++ [a] := (infix_append_singleton_iff.mp hs₁.1.1).resolve_left h1n
  have h2s : s₂ <:+ w ++ [a] := (infix_append_singleton_iff.mp hs₂.1.1).resolve_left h2n
  exact eq_of_new_pal_suffix hs₁.1.2 hs₂.1.2 h1s h2s h1n h2n

lemma card_palFactors_append_singleton_le {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (palFactors (w ++ [a])).card ≤ (palFactors w).card + 1 := by
  have hsub := palFactors_subset_append_singleton w a
  have hcard : (palFactors (w ++ [a])).card =
      (palFactors w).card + (palFactors (w ++ [a]) \ palFactors w).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hle : (palFactors w).card ≤ (palFactors (w ++ [a])).card := Finset.card_le_card hsub
    omega
  have hsdiff := card_palFactors_sdiff_le_one w a
  omega

lemma card_palFactors_append_singleton_eq_iff {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (palFactors (w ++ [a])).card = (palFactors w).card + 1 ↔
      ∃ s, s ≠ [] ∧ IsPal s ∧ s <:+ w ++ [a] ∧ ¬ (s <:+: w) := by
  have hsub := palFactors_subset_append_singleton w a
  have hcard : (palFactors (w ++ [a])).card =
      (palFactors w).card + (palFactors (w ++ [a]) \ palFactors w).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hle : (palFactors w).card ≤ (palFactors (w ++ [a])).card := Finset.card_le_card hsub
    omega
  have hsdiff := card_palFactors_sdiff_le_one w a
  constructor
  · intro heq
    have hpos : 0 < (palFactors (w ++ [a]) \ palFactors w).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨s, hs⟩
    simp only [Finset.mem_sdiff, mem_palFactors, not_and] at hs
    have hsn : ¬ (s <:+: w) := fun h => hs.2 h hs.1.2
    have hss : s <:+ w ++ [a] := (infix_append_singleton_iff.mp hs.1.1).resolve_left hsn
    have hsne : s ≠ [] := fun h => hsn (h ▸ List.nil_infix)
    exact ⟨s, hsne, hs.1.2, hss, hsn⟩
  · rintro ⟨s, _, hsp, hss, hsn⟩
    have hmem : s ∈ palFactors (w ++ [a]) \ palFactors w := by
      simp only [Finset.mem_sdiff, mem_palFactors]
      exact ⟨⟨infix_append_singleton_iff.mpr (Or.inr hss), hsp⟩, fun h => hsn h.1⟩
    have hpos : 1 ≤ (palFactors (w ++ [a]) \ palFactors w).card :=
      Finset.card_pos.mpr ⟨s, hmem⟩
    omega

/-- Droubay–Justin–Pirillo upper bound: a word of length `n` has at most `n + 1` palindromes. -/
theorem card_palFactors_le {α : Type*} [DecidableEq α] (w : List α) :
    (palFactors w).card ≤ w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [palFactors_nil]
    simp
  | append_singleton w a ih =>
    have h := card_palFactors_append_singleton_le w a
    simp only [List.length_append, List.length_singleton]
    omega

lemma card_palFactors_append_le {α : Type*} [DecidableEq α] (u v : List α) :
    (palFactors (u ++ v)).card ≤ (palFactors u).card + v.length := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    rw [← List.append_assoc]
    have h := card_palFactors_append_singleton_le (u ++ v) a
    simp only [List.length_append, List.length_singleton]
    omega

lemma card_palFactors_prepend_le {α : Type*} [DecidableEq α] (u v : List α) :
    (palFactors (u ++ v)).card ≤ (palFactors v).card + u.length := by
  have h := card_palFactors_append_le v.reverse u.reverse
  rw [← List.reverse_append, palFactors_reverse, palFactors_reverse, List.length_reverse] at h
  exact h

/-- Every factor (infix) of a rich word is rich. -/
theorem IsRich.of_infix {α : Type*} [DecidableEq α] {u w : List α}
    (hw : IsRich w) (hu : u <:+: w) : IsRich u := by
  rcases hu with ⟨s, t, rfl⟩
  unfold IsRich at *
  have h1 := card_palFactors_append_le (s ++ u) t
  have h2 := card_palFactors_prepend_le s u
  have h3 := card_palFactors_le u
  simp only [List.length_append] at hw
  omega

/-- Richness is preserved under reversal. -/
theorem IsRich.reverse {α : Type*} [DecidableEq α] {w : List α} (hw : IsRich w) :
    IsRich w.reverse := by
  unfold IsRich at *
  rw [palFactors_reverse, List.length_reverse]
  exact hw

/-- Richness is preserved under injective relabeling. -/
theorem IsRich.map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {w : List α} (hw : IsRich w) :
    IsRich (w.map f) := by
  unfold IsRich at *
  have himg : palFactors (w.map f) = (palFactors w).image (List.map f) := by
    ext v
    simp only [mem_palFactors, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, t, hst⟩, hv⟩
      have hlen : s.length + v.length + t.length = w.length := by
        have := congrArg List.length hst
        simp only [List.length_append, List.length_map] at this
        exact this
      let u := (w.drop s.length).take v.length
      have hmap_u : u.map f = v := by
        have h1 := congrArg (List.drop s.length) hst
        rw [List.append_assoc, List.drop_left, ← List.map_drop] at h1
        have h2 := congrArg (List.take v.length) h1
        rw [List.take_left, ← List.map_take] at h2
        exact h2.symm
      refine ⟨u, ⟨?_, ?_⟩, hmap_u⟩
      · refine ⟨w.take s.length, w.drop (s.length + v.length), ?_⟩
        have : w.take s.length ++ (w.drop s.length).take v.length =
            w.take (s.length + v.length) := by rw [List.take_add]
        rw [this, List.take_append_drop]
      · unfold IsPal at hv ⊢
        apply List.map_injective_iff.mpr hf
        rw [List.map_reverse, hmap_u, hv]
    · rintro ⟨u, ⟨⟨s, t, rfl⟩, hu⟩, rfl⟩
      exact ⟨⟨s.map f, t.map f, by simp [List.map_append]⟩, isPal_map f hu⟩
  rw [himg, Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf), List.length_map]
  exact hw

/-- Droubay–Justin–Pirillo (2001): `IsRich w ↔ HasUniPalSuffix w`. -/
theorem isRich_iff_hasUniPalSuffix {α : Type*} [DecidableEq α] (w : List α) :
    IsRich w ↔ HasUniPalSuffix w := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · intro _ n h1 h2; simp at h2; omega
    · intro _; unfold IsRich; rw [palFactors_nil]; simp
  | append_singleton w a ih =>
    constructor
    · intro hrich
      have hw_rich : IsRich w := hrich.of_infix ⟨[], [a], by simp⟩
      have hcard_eq : (palFactors (w ++ [a])).card = (palFactors w).card + 1 := by
        unfold IsRich at hrich hw_rich
        simp only [List.length_append, List.length_singleton] at hrich
        omega
      have hnew := (card_palFactors_append_singleton_eq_iff w a).mp hcard_eq
      intro n h1 hle
      simp only [List.length_append, List.length_singleton] at hle
      by_cases hn : n ≤ w.length
      · rw [List.take_append_of_le_length hn]
        exact (ih.mp hw_rich) n h1 hn
      · have hneq : n = w.length + 1 := by omega
        subst hneq
        have htake : (w ++ [a]).take (w.length + 1) = w ++ [a] := by
          rw [List.take_of_length_le (by simp)]
        rw [htake, List.dropLast_concat]
        exact hnew
    · intro huni
      have hw_uni : HasUniPalSuffix w := by
        intro n h1 hle
        have h := huni n h1 (by simp; omega)
        rwa [List.take_append_of_le_length hle] at h
      have hw_rich : IsRich w := ih.mpr hw_uni
      have hlast := huni (w.length + 1) (by omega) (by simp)
      have htake : (w ++ [a]).take (w.length + 1) = w ++ [a] := by
        rw [List.take_of_length_le (by simp)]
      rw [htake, List.dropLast_concat] at hlast
      have hcard_eq := (card_palFactors_append_singleton_eq_iff w a).mpr hlast
      unfold IsRich at hw_rich ⊢
      simp only [List.length_append, List.length_singleton]
      omega

/-- Palindromic Closure Theorem: if `p ++ s` is rich and `s` is a nonempty palindromic suffix
    that does not occur in `(p ++ s).dropLast`, then `p ++ s ++ p.reverse` is rich! -/
theorem IsRich.palClosure {α : Type*} [DecidableEq α] {p s : List α}
    (hps : IsRich (p ++ s)) (hs_ne : s ≠ []) (hs_pal : IsPal s)
    (hs_uni : ¬ (s <:+: (p ++ s).dropLast)) :
    IsRich (p ++ s ++ p.reverse) := by
  rw [isRich_iff_hasUniPalSuffix] at hps ⊢
  intro n h1 hle
  by_cases hn : n ≤ (p ++ s).length
  · rw [List.take_append_of_le_length hn]
    exact hps n h1 hn
  · set j := n - (p ++ s).length
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ p.length := by
      have hps_len : (p ++ s).length = p.length + s.length := List.length_append
      simp only [List.length_append, List.length_reverse] at hle
      omega
    have hn_eq : n = (p ++ s).length + j := by omega
    let q := p.reverse.take j
    have hq_len : q.length = j := by
      simp [q, hj_le]
    have hq_rev : q.reverse = p.drop (p.length - j) := by
      have h1 : p.reverse.take j = (p.drop (p.length - j)).reverse := by
        rw [List.reverse_drop]
        congr 1
        omega
      simp only [q, h1, List.reverse_reverse]
    have htake : (p ++ s ++ p.reverse).take n = p ++ s ++ q := by
      rw [hn_eq, List.take_append]
      have hle' : (p ++ s).length ≤ (p ++ s).length + j := Nat.le_add_right _ _
      rw [List.take_of_length_le hle']
      simp [q]
    let u := q.reverse ++ s ++ q
    refine ⟨u, ?_, isPal_append_reverse q.reverse s hs_pal |> fun h => by
        simpa [u, List.reverse_reverse] using h, ?_, ?_⟩
    · intro hu
      have : s = [] := by
        simp [u] at hu
        exact hu.2.1
      exact hs_ne this
    · refine ⟨p.take (p.length - j), ?_⟩
      rw [htake]
      simp only [u, hq_rev, ← List.append_assoc]
      rw [List.take_append_drop]
    · intro hinf
      rw [htake] at hinf
      have hq_ne : q ≠ [] := by
        intro hq
        have := congrArg List.length hq
        simp [hq_len] at this
        omega
      have hdl : (p ++ s ++ q).dropLast = p ++ s ++ q.dropLast :=
        List.dropLast_append_of_ne_nil hq_ne
      rw [hdl] at hinf
      rcases hinf with ⟨a, b, hab⟩
      have ha_lt : a.length + j < p.length := by
        have hlen := congrArg List.length hab
        simp only [u, List.length_append, List.length_reverse, hq_len, List.length_dropLast] at hlen
        omega
      have hs_eq : (p ++ s ++ q.dropLast).drop (a.length + j) = s ++ q ++ b := by
        have h := congrArg (List.drop (a.length + j)) hab
        have hlen_aq : (a ++ q.reverse).length = a.length + j := by
          simp [hq_len]
        have hrew : a ++ u ++ b = (a ++ q.reverse) ++ (s ++ q ++ b) := by
          simp [u, List.append_assoc]
        rw [hrew, ← hlen_aq, List.drop_left] at h
        rw [hlen_aq] at h
        exact h.symm
      have hdrop_dl : ((p ++ s).dropLast).drop (a.length + j) =
          s ++ (q ++ b).take ((p ++ s).length - 1 - (a.length + j) - s.length) := by
        have hps_len : (p ++ s).length = p.length + s.length := List.length_append
        have hs_pos : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff_ne_nil.mpr hs_ne).ne'
        have hpre : (p ++ s).dropLast = (p ++ s ++ q.dropLast).take ((p ++ s).length - 1) := by
          rw [List.take_append_of_le_length (by omega), List.dropLast_eq_take]
        rw [hpre, List.drop_take, hs_eq]
        have hle_s : s.length ≤ (p ++ s).length - 1 - (a.length + j) := by omega
        rw [List.append_assoc, List.take_append]
        have : s.take ((p ++ s).length - 1 - (a.length + j)) = s :=
          List.take_of_length_le hle_s
        rw [this]
      apply hs_uni
      refine ⟨((p ++ s).dropLast).take (a.length + j),
        (q ++ b).take ((p ++ s).length - 1 - (a.length + j) - s.length), ?_⟩
      rw [List.append_assoc, ← hdrop_dl, List.take_append_drop]

/-- Helper for extending richness by one letter. -/
lemma IsRich.append_singleton {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (hw : IsRich w) (s : List α) (hs_ne : s ≠ []) (hs_pal : IsPal s)
    (hs_suf : s <:+ w ++ [a]) (hs_uni : ¬ (s <:+: w)) :
    IsRich (w ++ [a]) := by
  have hcard := (card_palFactors_append_singleton_eq_iff w a).mpr ⟨s, hs_ne, hs_pal, hs_suf, hs_uni⟩
  unfold IsRich at hw ⊢
  simp only [List.length_append, List.length_singleton]
  omega

/-- Finite factor of an infinite word `w : ℕ → α` starting at `i` of length `m`. -/
def factor {α : Type*} (w : ℕ → α) (i m : ℕ) : List α :=
  List.ofFn (fun j : Fin m => w (i + j.val))

lemma factor_length {α : Type*} (w : ℕ → α) (i m : ℕ) :
    (factor w i m).length = m := by
  simp [factor]

/-- An infinite word is rich iff every finite factor is rich. -/
def IsInfRich {α : Type*} [DecidableEq α] (w : ℕ → α) : Prop :=
  ∀ i m, IsRich (factor w i m)

/-- A finite word `u` has period `t > 0` iff `u[i] = u[i + t]` whenever `i + t < u.length`. -/
def HasPeriod {α : Type*} (u : List α) (t : ℕ) : Prop :=
  0 < t ∧ ∀ i (hi : i + t < u.length), u[i]'(by omega) = u[i + t]'hi

/-- A finite word is `2^+`-free (overlap-free) iff no factor has `u.length > 2 * t`. -/
def OverlapFree {α : Type*} (w : List α) : Prop :=
  ∀ u, u <:+: w → ∀ t, HasPeriod u t → u.length ≤ 2 * t

/-- An infinite word avoids fractional exponent strictly greater than `p / q`
    (i.e. has critical exponent `ce(w) ≤ p / q`). -/
def AvoidsExpGt {α : Type*} (w : ℕ → α) (p q : ℕ) : Prop :=
  ∀ i m t, HasPeriod (factor w i m) t → q * m ≤ p * t

/-! ## Section 2: Lemma 5 (Unique Real Root & Strict Disproof Inequality) -/

/-- The characteristic polynomial `f_r(x) = x^(2r+1) - 2 x^(2r) - 1 = x^(2r) * (x - 2) - 1`. -/
def charPoly (r : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * r + 1) - 2 * x ^ (2 * r) - 1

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

/-! ## Section 3: Lemma 1 (Inductive `2^+`-Free Rich Palindromes `B_r`, `A_r`, `R_r`) -/

/-- Inductive family `B_r` over `{1, ..., r}` for `r ≥ 2`:
    `B 2 = 12122121`, `A r = B (r-1) r B (r-1)`, `B r = A r r r A r`. -/
def B : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => [1, 2, 1, 2, 2, 1, 2, 1]
  | r + 3 =>
    let b := B (r + 2)
    let a := b ++ [r + 3] ++ b
    a ++ [r + 3, r + 3] ++ a

/-- Intermediate palindrome `A r = B (r - 1) ++ [r] ++ B (r - 1)` for `r ≥ 3`. -/
def A (r : ℕ) : List ℕ :=
  B (r - 1) ++ [r] ++ B (r - 1)

/-- Main `2^+`-free rich palindrome `R r = B r ++ B r` for `r ≥ 2`. -/
def R (r : ℕ) : List ℕ :=
  B r ++ B r

lemma B_two : B 2 = [1, 2, 1, 2, 2, 1, 2, 1] := rfl

lemma A_succ (r : ℕ) : A (r + 1) = B r ++ [r + 1] ++ B r := rfl

lemma B_succ {r : ℕ} (hr : 2 ≤ r) :
    B (r + 1) = A (r + 1) ++ [r + 1, r + 1] ++ A (r + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2 m]
  rfl

lemma R_def (r : ℕ) : R r = B r ++ B r := rfl

lemma B_length_formula {r : ℕ} (hr : 2 ≤ r) :
    12 * (B r).length = 7 * 4 ^ r - 16 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [B_succ hm, A_succ]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h4 : 16 ≤ 4 ^ m := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]
    omega

lemma R_length_formula {r : ℕ} (hr : 2 ≤ r) :
    6 * (R r).length = 7 * 4 ^ r - 16 := by
  have hb := B_length_formula hr
  rw [R_def, List.length_append]
  omega

lemma B_length_ge_eight {r : ℕ} (hr : 2 ≤ r) : 8 ≤ (B r).length := by
  have hb := B_length_formula hr
  have h4 : 16 ≤ 4 ^ r := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  omega

lemma R_length_ge_sixteen {r : ℕ} (hr : 2 ≤ r) : 16 ≤ (R r).length := by
  have hb := B_length_ge_eight hr
  rw [R_def, List.length_append]
  omega

lemma B_mem_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (hc : c ∈ B r) :
    1 ≤ c ∧ c ≤ r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [B_two] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  | succ m hm ih =>
    rw [B_succ hm, A_succ] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((h | rfl) | h) | (rfl | rfl)) | ((h | rfl) | h)
    all_goals try exact ⟨by omega, by omega⟩
    all_goals have := ih h; omega

lemma R_mem_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (hc : c ∈ R r) :
    1 ≤ c ∧ c ≤ r := by
  rw [R_def, List.mem_append] at hc
  rcases hc with h | h <;> exact B_mem_bounds hr h

lemma not_mem_B_succ {r : ℕ} (hr : 2 ≤ r) : r + 1 ∉ B r := by
  intro h
  have := B_mem_bounds hr h
  omega

lemma zero_not_mem_R {r : ℕ} (hr : 2 ≤ r) : 0 ∉ R r := by
  intro h
  have := R_mem_bounds hr h
  omega

lemma B_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (B r) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [B_succ hm]
    have ha : IsPal (A (m + 1)) := by
      rw [A_succ]
      have h := isPal_append_reverse (B m) [m + 1] (isPal_singleton (m + 1))
      rwa [ih] at h
    have h := isPal_append_reverse (A (m + 1)) [m + 1, m + 1] rfl
    rwa [ha] at h

lemma A_isPal {r : ℕ} (hr : 3 ≤ r) : IsPal (A r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hm : 2 ≤ m + 2 := by omega
  have hrew : 3 + m = (m + 2) + 1 := by omega
  rw [hrew, A_succ]
  have h := isPal_append_reverse (B (m + 2)) [m + 3] (isPal_singleton (m + 3))
  rwa [B_isPal hm] at h

lemma R_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (R r) := by
  unfold IsPal
  rw [R_def, List.reverse_append, B_isPal hr]

lemma B_head? {r : ℕ} (hr : 2 ≤ r) : (B r).head? = some 1 := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [B_succ hm, A_succ]
    have hne : B m ≠ [] := by
      intro h; have := B_length_ge_eight hm; rw [h] at this; simp at this
    simp [ih]

lemma getElem_of_getElem?_eq_some {α : Type*} {l : List α} {i : ℕ} {a : α}
    (hi : i < l.length) (h : l[i]? = some a) : l[i]'hi = a := by
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

lemma B_getElem_zero {r : ℕ} (hr : 2 ≤ r) :
    (B r)[0]'(by have := B_length_ge_eight hr; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  rw [← List.head?_eq_getElem?]
  exact B_head? hr

lemma R_getElem_zero {r : ℕ} (hr : 2 ≤ r) :
    (R r)[0]'(by have := R_length_ge_sixteen hr; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  rw [R_def, List.getElem?_append_left (by have := B_length_ge_eight hr; omega),
      List.getElem?_eq_getElem (by have := B_length_ge_eight hr; omega)]
  exact congrArg some (B_getElem_zero hr)

/-! ### Decidable checkers for the finite base case `r = 2` (`|R 2| = 16`) -/

private def isInfixBool (u w : List ℕ) : Bool :=
  (List.range (w.length + 1)).any fun i => (w.drop i).take u.length == u

private lemma isInfixBool_eq_true_iff (u w : List ℕ) :
    isInfixBool u w = true ↔ u <:+: w := by
  simp only [isInfixBool, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_⟩
    calc w.take i ++ u ++ w.drop (i + u.length)
        = w.take i ++ (w.drop i).take u.length ++ w.drop (i + u.length) := by rw [hi]
      _ = w.take (i + u.length) ++ w.drop (i + u.length) := by rw [List.take_add]
      _ = w := List.take_append_drop _ _
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    simp

private def checkHasUniPalSuffix (w : List ℕ) : Bool :=
  (List.range w.length).all fun k =>
    let p := w.take (k + 1)
    let p' := p.dropLast
    (List.range (k + 1)).any fun i =>
      let s := p.drop i
      decide (s.reverse = s) && !isInfixBool s p'

private lemma hasUniPalSuffix_of_check {w : List ℕ} (h : checkHasUniPalSuffix w = true) :
    HasUniPalSuffix w := by
  intro n h1 hle
  simp only [checkHasUniPalSuffix, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h (n - 1) (by omega) with ⟨i, hi, hpal, hnot⟩
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hi hpal hnot
  let p := w.take n
  let s := p.drop i
  refine ⟨s, ?_, hpal, List.drop_suffix i p, ?_⟩
  · intro hs
    have hlen : s.length = p.length - i := List.length_drop
    have hplen : p.length = n := List.length_take_of_le hle
    rw [hs] at hlen
    simp at hlen
    omega
  · intro hinf
    have := (isInfixBool_eq_true_iff s p.dropLast).mpr hinf
    rw [this] at hnot
    exact Bool.noConfusion hnot

private def checkOverlapFree (w : List ℕ) : Bool :=
  (List.range w.length).all fun a =>
    (List.range w.length).all fun p0 =>
      let p := p0 + 1
      if a + 2 * p + 1 ≤ w.length then
        (List.range (p + 1)).any fun j => w[a + j]? != w[a + j + p]?
      else true

private lemma overlapFree_of_check {w : List ℕ} (h : checkOverlapFree w = true) :
    OverlapFree w := by
  intro u hu t ⟨ht0, hper⟩
  by_contra hgt
  push Not at hgt
  rcases hu with ⟨pre, suf, hps⟩
  have ha_lt : pre.length < w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  have ht_lt : t - 1 < w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  simp only [checkOverlapFree, List.all_eq_true, List.mem_range] at h
  have h1 := h pre.length ha_lt (t - 1) ht_lt
  have ht_eq : t - 1 + 1 = t := by omega
  rw [ht_eq] at h1
  have hbound : pre.length + 2 * t + 1 ≤ w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  rw [if_pos hbound, List.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hne⟩
  rw [List.mem_range] at hj
  have hj_u : j + t < u.length := by omega
  have hget1 : w[pre.length + j]? = some (u[j]'(by omega)) := by
    rw [← hps, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  have hget2 : w[pre.length + j + t]? = some (u[j + t]'hj_u) := by
    rw [← hps, List.append_assoc, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hj_u, List.getElem?_eq_getElem hj_u]
  rw [hget1, hget2, hper j hj_u] at hne
  simp at hne

private lemma R_two_isRich : IsRich (R 2) := by
  rw [isRich_iff_hasUniPalSuffix]
  apply hasUniPalSuffix_of_check
  decide

private lemma R_two_overlapFree : OverlapFree (R 2) := by
  apply overlapFree_of_check
  decide

/-! ### Helper: element-avoiding factors of separated concatenations -/

lemma infix_of_not_mem_sep {α : Type*} {u x y : List α} {a : α}
    (ha : a ∉ u) (h : u <:+: x ++ [a] ++ y) :
    u <:+: x ∨ u <:+: y := by
  rcases h with ⟨s, t, hst⟩
  by_cases hle : s.length + u.length ≤ x.length
  · left
    refine ⟨s, (x.drop (s.length + u.length)), ?_⟩
    have h1 := congrArg (List.take x.length) hst
    have h1_rhs : (x ++ [a] ++ y).take x.length = x := by
      rw [List.append_assoc, List.take_left]
    rw [h1_rhs] at h1
    have h2 : (s ++ u ++ t).take x.length = s ++ u ++ t.take (x.length - (s.length + u.length)) := by
      rw [List.take_append]
      have hle' : (s ++ u).length ≤ x.length := by simp; omega
      rw [List.take_of_length_le hle']
      simp [List.length_append]
    rw [h2] at h1
    have h3 := congrArg (List.drop (s.length + u.length)) h1
    have hlen : (s ++ u).length = s.length + u.length := List.length_append
    rw [← hlen, List.drop_left, hlen] at h3
    rw [← h3, h1]
  · by_cases hge : x.length + 1 ≤ s.length
    · right
      refine ⟨s.drop (x.length + 1), t, ?_⟩
      have h1 := congrArg (List.drop (x.length + 1)) hst
      have hlen : (x ++ [a]).length = x.length + 1 := by simp
      have h1_rhs : (x ++ [a] ++ y).drop (x.length + 1) = y := by
        rw [← hlen, List.drop_left]
      rw [h1_rhs] at h1
      have h2 : (s ++ u ++ t).drop (x.length + 1) = s.drop (x.length + 1) ++ u ++ t := by
        rw [List.append_assoc, List.drop_append_of_le_length hge, List.append_assoc]
      rw [h2] at h1
      exact h1
    · exfalso
      have hs_le : s.length ≤ x.length := by omega
      have hidx : x.length - s.length < u.length := by omega
      have hget1 : (x ++ [a] ++ y)[x.length]? = some a := by
        rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
        simp
      have hget2 : (s ++ u ++ t)[x.length]? = some (u[x.length - s.length]'hidx) := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right hs_le,
            List.getElem?_eq_getElem hidx]
      rw [hst] at hget2
      have heq : a = u[x.length - s.length]'hidx := Option.some.inj (hget1.symm.trans hget2)
      exact ha (heq ▸ List.getElem_mem hidx)

/-- Index characterization of `r + 1` inside `R (r + 1)` (`L = (B r).length`). -/
def isRIdx (L x : ℕ) : Prop :=
  x = L ∨ x = 2 * L + 1 ∨ x = 2 * L + 2 ∨ x = 3 * L + 3 ∨
  x = 5 * L + 4 ∨ x = 6 * L + 5 ∨ x = 6 * L + 6 ∨ x = 7 * L + 7

lemma R_succ_expand {r : ℕ} (hr : 2 ≤ r) :
    R (r + 1) =
      B r ++ [r + 1] ++ B r ++ [r + 1] ++ [r + 1] ++ B r ++ [r + 1] ++ B r ++
      B r ++ [r + 1] ++ B r ++ [r + 1] ++ [r + 1] ++ B r ++ [r + 1] ++ B r := by
  rw [R_def, B_succ hr, A_succ]
  simp [List.append_assoc]

lemma R_succ_getElem?_eq_iff {r : ℕ} (hr : 2 ≤ r) {x : ℕ} (hx : x < (R (r + 1)).length) :
    (R (r + 1))[x]? = some (r + 1) ↔ isRIdx (B r).length x := by
  set L := (B r).length
  have hnot : ∀ i, (B r)[i]? ≠ some (r + 1) := fun i heq =>
    not_mem_B_succ hr (List.mem_of_getElem? heq)
  have hA_len : (A (r + 1)).length = 2 * L + 1 := by
    rw [A_succ]; simp [L]; omega
  have hB_len : (B (r + 1)).length = 4 * L + 4 := by
    rw [B_succ hr]; simp [hA_len]; omega
  have hA_iff : ∀ y, y < (A (r + 1)).length →
      ((A (r + 1))[y]? = some (r + 1) ↔ y = L) := by
    intro y hy
    rw [A_succ]
    by_cases h1 : y < L
    · rw [List.getElem?_append_left (by simp [L]; omega), List.getElem?_append_left h1]
      exact ⟨fun h => absurd h (hnot y), fun h => by omega⟩
    · by_cases h2 : y = L
      · subst h2
        rw [List.getElem?_append_left (by simp [L]), List.getElem?_append_right (le_refl _)]
        simp
      · rw [List.getElem?_append_right (by simp; omega)]
        exact ⟨fun h => absurd h (hnot _), fun h => by omega⟩
  have hB_iff : ∀ y, y < (B (r + 1)).length →
      ((B (r + 1))[y]? = some (r + 1) ↔ y = L ∨ y = 2 * L + 1 ∨ y = 2 * L + 2 ∨ y = 3 * L + 3) := by
    intro y hy
    rw [B_succ hr]
    by_cases h1 : y < 2 * L + 1
    · rw [List.getElem?_append_left (by simp [hA_len]; omega),
          List.getElem?_append_left (by omega)]
      rw [hA_iff y (by omega)]
      omega
    · by_cases h2 : y = 2 * L + 1
      · subst h2
        rw [List.getElem?_append_left (by simp [hA_len]),
            List.getElem?_append_right (by omega)]
        simp [hA_len]
      · by_cases h3 : y = 2 * L + 2
        · subst h3
          rw [List.getElem?_append_left (by simp [hA_len]),
              List.getElem?_append_right (by omega)]
          have hsub : 2 * L + 2 - (A (r + 1)).length = 1 := by omega
          simp [hsub]
        · rw [List.getElem?_append_right (by simp [hA_len]; omega)]
          have hsub : y - (A (r + 1) ++ [r + 1, r + 1]).length = y - (2 * L + 3) := by
            simp [hA_len]
          rw [hsub, hA_iff (y - (2 * L + 3)) (by omega)]
          omega
  rw [R_def]
  by_cases h1 : x < 4 * L + 4
  · rw [List.getElem?_append_left (by omega), hB_iff x (by omega)]
    unfold isRIdx; omega
  · rw [List.getElem?_append_right (by omega)]
    have hsub : x - (B (r + 1)).length = x - (4 * L + 4) := by omega
    rw [hsub, hB_iff (x - (4 * L + 4)) (by rw [R_def, List.length_append] at hx; omega)]
    unfold isRIdx; omega

lemma R_succ_getElem_eq_iff {r : ℕ} (hr : 2 ≤ r) {x : ℕ} (hx : x < (R (r + 1)).length) :
    (R (r + 1))[x]'hx = r + 1 ↔ isRIdx (B r).length x := by
  rw [← R_succ_getElem?_eq_iff hr hx, List.getElem?_eq_getElem hx]
  exact Option.some_inj.symm

/-- Helper: `r + 1` occurs only once in `A (r + 1)`. -/
lemma A_succ_not_infix_two_r {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([r + 1] ++ B r ++ [r + 1] <:+: A (r + 1)) := by
  rintro ⟨s, t, hst⟩
  have hlen : s.length + ((B r).length + 2) + t.length = 2 * (B r).length + 1 := by
    have := congrArg List.length hst
    rw [A_succ] at this
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hget : ∀ k, (A (r + 1))[k]? = some (r + 1) → k = (B r).length := by
    intro k heq
    have hnot : ∀ i, (B r)[i]? ≠ some (r + 1) := fun i h =>
      not_mem_B_succ hr (List.mem_of_getElem? h)
    rw [A_succ] at heq
    by_cases h1 : k < (B r).length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1] at heq
      exact absurd heq (hnot k)
    · by_cases h2 : k = (B r).length
      · exact h2
      · rw [List.getElem?_append_right (by simp; omega)] at heq
        exact absurd heq (hnot _)
  have h1 : (A (r + 1))[s.length]? = some (r + 1) := by
    rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
    simp
  have h2 : (A (r + 1))[s.length + (B r).length + 1]? = some (r + 1) := by
    rw [← hst, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have : s.length + (B r).length + 1 - s.length = (B r).length + 1 := by omega
    rw [this, List.getElem?_append_right (by simp)]
    simp
  have e1 := hget _ h1
  have e2 := hget _ h2
  omega

/-- Inductive richness of `B r` and `R r` for all `r ≥ 2`. -/
theorem B_R_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (B r) ∧ IsRich (R r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨R_two_isRich.of_infix ⟨[], B 2, by simp [R_def]⟩, R_two_isRich⟩
  | succ m hm ih =>
    rcases ih with ⟨ihB, ihR⟩
    set L := (B m).length
    have hL : 8 ≤ L := B_length_ge_eight hm
    -- 1. A (m + 1) is rich via palClosure of B m ++ [m + 1]
    have hA_rich : IsRich (A (m + 1)) := by
      have h1 : IsRich (B m ++ [m + 1]) := by
        apply ihB.append_singleton [m + 1] (by simp) (isPal_singleton _) (List.suffix_append _ _)
        intro hinf
        exact not_mem_B_succ hm (hinf.subset (by simp))
      have h2 := h1.palClosure (by simp) (isPal_singleton (m + 1)) (by
        rw [List.dropLast_concat]
        intro hinf
        exact not_mem_B_succ hm (hinf.subset (by simp)))
      rw [B_isPal hm] at h2
      simpa [A_succ, List.append_assoc] using h2
    -- 2. B (m + 1) is rich via palClosure of A (m + 1) ++ [m + 1, m + 1]
    have hB_rich : IsRich (B (m + 1)) := by
      have hA1_rich : IsRich (A (m + 1) ++ [m + 1]) := by
        apply hA_rich.append_singleton ([m + 1] ++ B m ++ [m + 1]) (by simp)
        · have hp := isPal_append_reverse [m + 1] (B m) (B_isPal hm)
          simpa [List.append_assoc] using hp
        · refine ⟨B m, ?_⟩
          simp [A_succ, List.append_assoc]
        · exact A_succ_not_infix_two_r hm
      have hno_rr : ¬ ([m + 1, m + 1] <:+: A (m + 1) ++ [m + 1]) := by
        rintro ⟨s, t, hst⟩
        have hlen : s.length + 2 + t.length = 2 * L + 2 := by
          have := congrArg List.length hst
          rw [A_succ] at this; simp [L] at this; omega
        have hget : ∀ k, k < 2 * L + 2 →
            (A (m + 1) ++ [m + 1])[k]? = some (m + 1) → k = L ∨ k = 2 * L + 1 := by
          intro k hk heq
          by_cases hlt : k < 2 * L + 1
          · rw [List.getElem?_append_left (by rw [A_succ]; simp [L]; omega)] at heq
            have hnot : ∀ i, (B m)[i]? ≠ some (m + 1) := fun i h =>
              not_mem_B_succ hm (List.mem_of_getElem? h)
            rw [A_succ] at heq
            by_cases h1 : k < L
            · rw [List.getElem?_append_left (by simp [L]; omega), List.getElem?_append_left h1] at heq
              exact absurd heq (hnot k)
            · by_cases h2 : k = L
              · exact Or.inl h2
              · rw [List.getElem?_append_right (by simp [L]; omega)] at heq
                exact absurd heq (hnot _)
          · right; omega
        have g1 : (A (m + 1) ++ [m + 1])[s.length]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
          simp
        have g2 : (A (m + 1) ++ [m + 1])[s.length + 1]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
          have : s.length + 1 - s.length = 1 := by omega
          simp [this]
        have e1 := hget _ (by omega) g1
        have e2 := hget _ (by omega) g2
        omega
      have hA2_rich : IsRich (A (m + 1) ++ [m + 1, m + 1]) := by
        have hrew : A (m + 1) ++ [m + 1, m + 1] = (A (m + 1) ++ [m + 1]) ++ [m + 1] := by simp
        rw [hrew]
        apply hA1_rich.append_singleton [m + 1, m + 1] (by simp) rfl
        · refine ⟨A (m + 1), by simp⟩
        · exact hno_rr
      have hcl := hA2_rich.palClosure (by simp) (rfl : IsPal [m + 1, m + 1]) (by
        have hdl : (A (m + 1) ++ [m + 1, m + 1]).dropLast = A (m + 1) ++ [m + 1] := by
          rw [List.dropLast_append_of_ne_nil (by simp)]; rfl
        rw [hdl]; exact hno_rr)
      have hApal : IsPal (A (m + 1)) := A_isPal (by omega)
      rw [hApal] at hcl
      simpa [B_succ hm, List.append_assoc] using hcl
    -- 3. R (m + 1) is rich: first B (m + 1) ++ B m, then + [m + 1], then palClosure!
    have hR_rich : IsRich (R (m + 1)) := by
      -- Step 3a: B (m + 1) ++ B m is rich
      have hBB_rich : IsRich (B (m + 1) ++ B m) := by
        rw [isRich_iff_hasUniPalSuffix]
        intro n h1 hle
        by_cases hn : n ≤ (B (m + 1)).length
        · rw [List.take_append_of_le_length hn]
          exact (isRich_iff_hasUniPalSuffix _).mp hB_rich n h1 hn
        · set t := n - (B (m + 1)).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ L := by
            simp only [List.length_append] at hle; omega
          have hR_uni := (isRich_iff_hasUniPalSuffix _).mp ihR (L + t) (by omega)
            (by rw [R_def, List.length_append]; omega)
          rcases hR_uni with ⟨u, hu_ne, hu_pal, hu_suf, hu_not⟩
          have htake_R : (R m).take (L + t) = B m ++ (B m).take t := by
            rw [R_def, List.take_append]
            have : (B m).take (L + t) = B m := List.take_of_length_le (by omega)
            rw [this]
            simp [L]
          rw [htake_R] at hu_suf hu_not
          have htake_BB : (B (m + 1) ++ B m).take n = B (m + 1) ++ (B m).take t := by
            have hn_eq : n = (B (m + 1)).length + t := by omega
            rw [hn_eq, List.take_append]
            rw [List.take_of_length_le (Nat.le_add_right _ _)]
            simp
          have hpref_B : B (m + 1) = (A (m + 1) ++ [m + 1, m + 1] ++ B m ++ [m + 1]) ++ B m := by
            rw [B_succ hm, A_succ]; simp [List.append_assoc]
          refine ⟨u, hu_ne, hu_pal, ?_, ?_⟩
          · rw [htake_BB, hpref_B, List.append_assoc]
            exact hu_suf.trans (List.suffix_append _ _)
          · rw [htake_BB]
            have ht_ne : (B m).take t ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take_of_le htle] at this; simp at this; omega
            rw [List.dropLast_append_of_ne_nil ht_ne]
            rw [List.dropLast_append_of_ne_nil ht_ne] at hu_not
            intro hinf
            -- u has no (m + 1) because u is a factor of R m
            have hu_no : m + 1 ∉ u := by
              intro hmem
              have hu_in_R : u <:+: R m :=
                hu_suf.isInfix.trans (htake_R ▸ (List.take_prefix (L + t) (R m)).isInfix)
              exact not_mem_B_succ hm (by
                have hbd := R_mem_bounds hm (hu_in_R.subset hmem)
                omega)
            have hdecomp : B (m + 1) ++ ((B m).take t).dropLast =
                (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++ [m + 1] ++
                  (B m ++ ((B m).take t).dropLast) := by
              rw [B_succ hm, A_succ]; simp [List.append_assoc]
            rw [hdecomp] at hinf
            have hu_not_B : ¬ (u <:+: B m) := fun h =>
              hu_not (h.trans ⟨[], ((B m).take t).dropLast, by simp⟩)
            rcases infix_of_not_mem_sep hu_no hinf with hleft | hright
            · rcases infix_of_not_mem_sep hu_no (by simpa [List.append_assoc] using hleft :
                  u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with hleft2 | hB3
              · rcases infix_of_not_mem_sep hu_no (by simpa [List.append_assoc] using hleft2 :
                    u <:+: (B m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with hleft3 | hnil
                · rcases infix_of_not_mem_sep hu_no hleft3 with hB1 | hB2
                  · exact hu_not_B hB1
                  · exact hu_not_B hB2
                · exact hu_ne (List.infix_nil.mp hnil)
              · exact hu_not_B hB3
            · exact hu_not hright
      -- Step 3b: [m+1] ++ R m ++ [m+1] does not occur in B (m + 1) ++ B m
      have hno_rRr : ¬ ([m + 1] ++ R m ++ [m + 1] <:+: B (m + 1) ++ B m) := by
        rintro ⟨s, t, hst⟩
        have hlen_BB : (B (m + 1) ++ B m).length = 5 * L + 4 := by
          rw [List.length_append, B_succ hm, A_succ]; simp [L]; omega
        have hlen_R : (R m).length = 2 * L := by rw [R_def, List.length_append]; omega
        have hs_le : s.length + 2 * L + 2 ≤ 5 * L + 4 := by
          have := congrArg List.length hst
          rw [hlen_BB] at this
          simp only [List.length_append, List.length_singleton, hlen_R] at this
          omega
        have hsub : B (m + 1) ++ B m <+: R (m + 1) := by
          refine ⟨[m + 1] ++ B m ++ [m + 1, m + 1] ++ A (m + 1), ?_⟩
          rw [R_def, B_succ hm, A_succ]; simp [List.append_assoc]
        have hget : ∀ k, k < 5 * L + 4 →
            (B (m + 1) ++ B m)[k]? = some (m + 1) → isRIdx L k := by
          intro k hk heq
          rcases hsub with ⟨rest, hrest⟩
          have hk' : k < (R (m + 1)).length := by
            rw [← hrest, List.length_append, hlen_BB]; omega
          have heq' : (R (m + 1))[k]? = some (m + 1) := by
            rw [← hrest, List.getElem?_append_left (by omega)]; exact heq
          exact (R_succ_getElem?_eq_iff hm hk').mp heq'
        have g1 : (B (m + 1) ++ B m)[s.length]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp [hlen_R]),
              List.getElem?_append_right (le_refl _)]
          simp
        have g2 : (B (m + 1) ++ B m)[s.length + 2 * L + 1]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp [hlen_R]; omega),
              List.getElem?_append_right (by omega)]
          have : s.length + 2 * L + 1 - s.length = 2 * L + 1 := by omega
          rw [this, List.getElem?_append_right (by simp [hlen_R])]
          simp [hlen_R]
        have i1 := hget s.length (by omega) g1
        have i2 := hget (s.length + 2 * L + 1) (by omega) g2
        unfold isRIdx at i1 i2
        omega
      -- Step 3c: extend by [m + 1] and apply palClosure!
      have hBB1_rich : IsRich (B (m + 1) ++ B m ++ [m + 1]) := by
        apply hBB_rich.append_singleton ([m + 1] ++ R m ++ [m + 1]) (by simp)
        · have hp := isPal_append_reverse [m + 1] (R m) (R_isPal hm)
          simpa [List.append_assoc] using hp
        · refine ⟨A (m + 1) ++ [m + 1, m + 1] ++ B m, ?_⟩
          rw [B_succ hm, A_succ, R_def]; simp [List.append_assoc]
        · exact hno_rRr
      let p := A (m + 1) ++ [m + 1, m + 1] ++ B m
      let s := [m + 1] ++ R m ++ [m + 1]
      have hps_eq : p ++ s = B (m + 1) ++ B m ++ [m + 1] := by
        simp only [p, s, B_succ hm, A_succ, R_def, List.append_assoc]
      have hps_rich : IsRich (p ++ s) := by rw [hps_eq]; exact hBB1_rich
      have hcl := hps_rich.palClosure (by simp [s]) (by
        have hp := isPal_append_reverse [m + 1] (R m) (R_isPal hm)
        simpa [s, List.append_assoc] using hp) (by
        rw [hps_eq, List.dropLast_concat]; exact hno_rRr)
      have hR_eq : p ++ s ++ p.reverse = R (m + 1) := by
        have hApal : (A (m + 1)).reverse = A (m + 1) := A_isPal (by omega)
        have hBpal : (B m).reverse = B m := B_isPal hm
        have hprev : p.reverse = B m ++ [m + 1, m + 1] ++ A (m + 1) := by
          simp only [p, List.reverse_append, hBpal, hApal, List.append_assoc]
          rfl
        rw [hprev]
        simp only [p, s, R_def, B_succ hm, A_succ, List.append_assoc]
      rw [hR_eq] at hcl
      exact hcl
    exact ⟨hB_rich, hR_rich⟩

lemma B_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (B r) := (B_R_isRich hr).1
lemma R_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (R r) := (B_R_isRich hr).2

/-- Pure linear arithmetic core of `2^+`-freeness of `R (r + 1)`. -/
private lemma no_overlap_isRIdx {L a p : ℕ} (hL : 8 ≤ L) (hp : 1 ≤ p)
    (hbound : a + 2 * p + 1 ≤ 8 * L + 8)
    (hex : ∃ x, a ≤ x ∧ x < a + 2 * p + 1 ∧ isRIdx L x)
    (hper : ∀ x, a ≤ x → x + p < a + 2 * p + 1 → (isRIdx L x ↔ isRIdx L (x + p))) :
    False := by
  -- First deduce there is a pair (x, x + p) both in isRIdx L
  have hpair : ∃ x, isRIdx L x ∧ isRIdx L (x + p) := by
    rcases hex with ⟨x, hax, hxlt, hxR⟩
    by_cases hxp : x + p < a + 2 * p + 1
    · exact ⟨x, hxR, (hper x hax hxp).mp hxR⟩
    · have hsub : a ≤ x - p := by omega
      have hadd : x - p + p = x := by omega
      exact ⟨x - p, (hper (x - p) hsub (by omega)).mpr (hadd.symm ▸ hxR), hadd.symm ▸ hxR⟩
  -- Helper: test a single witness x where isRIdx L x and isRIdx L (x + p) differ
  have check_witness : ∀ x, a ≤ x → x + p < a + 2 * p + 1 →
      ¬ (isRIdx L x ↔ isRIdx L (x + p)) → False := fun x h1 h2 hne => hne (hper x h1 h2)
  rcases hpair with ⟨x₀, hx1, hx2⟩
  -- Deduce the finite set of possible values of p ≤ 4L + 3
  have hp_cases : p = 1 ∨ p = L + 1 ∨ p = L + 2 ∨ p = 2 * L + 1 ∨
      p = 2 * L + 3 ∨ p = 3 * L + 2 ∨ p = 3 * L + 3 ∨ p = 4 * L + 3 := by
    unfold isRIdx at hx1 hx2
    omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 1: any r in [a, a+2]
    rcases hex with ⟨x, hax, hxlt, hxR⟩
    unfold isRIdx at hxR
    rcases hxR with hx | hx | hx | hx | hx | hx | hx | hx
    · by_cases h : L + 1 < a + 3
      · exact check_witness L (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (L - 1) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a = 2 * L + 1
      · exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (2 * L) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a ≤ 2 * L
      · exact check_witness (2 * L) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 3 * L + 4 < a + 3
      · exact check_witness (3 * L + 3) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (3 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 5 * L + 5 < a + 3
      · exact check_witness (5 * L + 4) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (5 * L + 3) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a = 6 * L + 5
      · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (6 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a ≤ 6 * L + 4
      · exact check_witness (6 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 7 * L + 8 < a + 3
      · exact check_witness (7 * L + 7) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (7 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = L + 1 (window length 2L + 3, a ≤ 6L + 5)
    by_cases h1 : a ≤ L + 1
    · exact check_witness (L + 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 2 * L + 1
      · exact check_witness (2 * L + 1) h2 (by omega) (by unfold isRIdx; omega)
      · by_cases h3 : a ≤ 3 * L + 3
        · exact check_witness (3 * L + 3) h3 (by omega) (by unfold isRIdx; omega)
        · by_cases h4 : a ≤ 4 * L + 3
          · exact check_witness (4 * L + 3) h4 (by omega) (by unfold isRIdx; omega)
          · by_cases h5 : a ≤ 5 * L + 5
            · exact check_witness (5 * L + 5) h5 (by omega) (by unfold isRIdx; omega)
            · exact check_witness (6 * L + 5) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = L + 2 (window length 2L + 5, a ≤ 6L + 3)
    by_cases h1 : a ≤ L - 1
    · exact check_witness (L - 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 2 * L + 2
      · exact check_witness (2 * L + 2) h2 (by omega) (by unfold isRIdx; omega)
      · by_cases h3 : a ≤ 3 * L + 3
        · exact check_witness (3 * L + 3) h3 (by omega) (by unfold isRIdx; omega)
        · by_cases h4 : a ≤ 4 * L + 2
          · exact check_witness (4 * L + 2) h4 (by omega) (by unfold isRIdx; omega)
          · by_cases h5 : a ≤ 5 * L + 3
            · exact check_witness (5 * L + 3) h5 (by omega) (by unfold isRIdx; omega)
            · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 2 * L + 1 (window length 4L + 3, a ≤ 4L + 5)
    by_cases h0 : a = 0
    · exact check_witness L (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h1 : a ≤ 2 * L + 2
      · exact check_witness (2 * L + 2) h1 (by omega) (by unfold isRIdx; omega)
      · by_cases h2 : a ≤ 4 * L + 4
        · exact check_witness (4 * L + 4) h2 (by omega) (by unfold isRIdx; omega)
        · exact check_witness (5 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 2 * L + 3 (window length 4L + 7, a ≤ 4L + 1)
    by_cases h1 : a ≤ 2 * L + 1
    · exact check_witness (2 * L + 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 3 * L + 3
      · exact check_witness (3 * L + 3) h2 (by omega) (by unfold isRIdx; omega)
      · exact check_witness (4 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 3 * L + 2 (window length 6L + 5, so a ≤ 2L + 3)
    by_cases h1 : a ≤ 2 * L + 1
    · exact check_witness (2 * L + 1) (by omega) (by omega) (by unfold isRIdx; omega)
    · exact check_witness (3 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 3 * L + 3 (window length 6L + 7, so a ≤ 2L + 1)
    exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 4 * L + 3 (window length 8L + 7, so a ≤ 1)
    exact check_witness (2 * L + 1) (by omega) (by omega) (by unfold isRIdx; omega)

/-- **Lemma 1 (`2^+`-freeness):** `R r` is strictly `2^+`-free for all `r ≥ 2`. -/
theorem R_overlapFree {r : ℕ} (hr : 2 ≤ r) : OverlapFree (R r) := by
  induction r, hr using Nat.le_induction with
  | base => exact R_two_overlapFree
  | succ m hm ih =>
    intro u hu p ⟨hp0, hper⟩
    by_contra hgt
    push Not at hgt
    by_cases hmem : m + 1 ∈ u
    · rcases hu with ⟨pre, suf, hps⟩
      set L := (B m).length
      have hRlen : (R (m + 1)).length = 8 * L + 8 := by
        rw [R_def, List.length_append, B_succ hm, A_succ]; simp [L]; omega
      have hbound : pre.length + 2 * p + 1 ≤ 8 * L + 8 := by
        have := congrArg List.length hps
        simp only [List.length_append] at this
        omega
      have hex : ∃ x, pre.length ≤ x ∧ x < pre.length + 2 * p + 1 ∧ isRIdx L x := by
        -- m + 1 ∈ u; pick index in u, shift into first 2p + 1 positions if needed
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨k, hk, hget⟩
        -- Reduce k modulo p into [0, 2p]
        have hex_small : ∃ j, j < 2 * p + 1 ∧ u[j]? = some (m + 1) := by
          have hmod : k % p < p := Nat.mod_lt k hp0
          refine ⟨k % p, by omega, ?_⟩
          have hstep : ∀ q (hq : q * p + k % p < u.length),
              u[k % p]'(by omega) = u[q * p + k % p]'hq := by
            intro q
            induction q with
            | zero => intro _; simp
            | succ q ihq =>
              intro hq
              have hq' : q * p + k % p < u.length := by
                have : (q + 1) * p = q * p + p := Nat.succ_mul q p
                omega
              rw [ihq hq']
              have hper' := hper (q * p + k % p) (by
                have : (q + 1) * p = q * p + p := Nat.succ_mul q p
                omega)
              have hidx : q * p + k % p + p = (q + 1) * p + k % p := by
                rw [Nat.succ_mul]; omega
              simpa [hidx] using hper'
          have hdiv : (k / p) * p + k % p = k := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod k p
          have h1 := hstep (k / p) (by omega)
          rw [List.getElem?_eq_getElem (by omega)]
          congr 1
          simpa [hdiv, hget] using h1
        rcases hex_small with ⟨j, hj, hju⟩
        refine ⟨pre.length + j, by omega, by omega, ?_⟩
        have hlt : pre.length + j < (R (m + 1)).length := by omega
        rw [← R_succ_getElem?_eq_iff hm hlt]
        have hgetR : (R (m + 1))[pre.length + j]? = u[j]? := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        rw [hgetR, hju]
      have hper' : ∀ x, pre.length ≤ x → x + p < pre.length + 2 * p + 1 →
          (isRIdx L x ↔ isRIdx L (x + p)) := by
        intro x h1 h2
        have hx1 : x < (R (m + 1)).length := by omega
        have hx2 : x + p < (R (m + 1)).length := by omega
        rw [← R_succ_getElem?_eq_iff hm hx1, ← R_succ_getElem?_eq_iff hm hx2]
        have g1 : (R (m + 1))[x]? = some (u[x - pre.length]'(by omega)) := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right h1, List.getElem?_eq_getElem (by omega)]
        have g2 : (R (m + 1))[x + p]? = some (u[x - pre.length + p]'(by omega)) := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
          congr 2; omega
        rw [g1, g2, hper (x - pre.length) (by omega)]
      exact no_overlap_isRIdx (B_length_ge_eight hm) hp0 hbound hex hper'
    · -- m + 1 ∉ u: u lies inside a copy of B m or R m, contradicting ih
      rw [R_succ_expand hm] at hu
      have hB_in_R : B m <:+: R m := ⟨[], B m, by simp [R_def]⟩
      have hR_not : ¬ (u <:+: R m) := fun h => by
        have := ih u h p ⟨hp0, hper⟩; omega
      have hB_not : ¬ (u <:+: B m) := fun h => hR_not (h.trans hB_in_R)
      -- Split R (m + 1) across the 8 occurrences of (m + 1)
      have hsplit : u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
          R m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++ [m + 1] ++ B m := by
        simpa [R_def, List.append_assoc] using hu
      rcases infix_of_not_mem_sep hmem hsplit with h1 | hB
      · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h1 :
            u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
              R m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with h2 | hB
        · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h2 :
              u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
                R m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with h3 | hnil
          · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h3 :
                u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
                  R m) ++ [m + 1] ++ B m) with h4 | hB
            · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h4 :
                  u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++
                    [m + 1] ++ R m) with h5 | hR
              · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h5 :
                    u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with h6 | hB
                · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h6 :
                      u <:+: (B m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with h7 | hnil
                  · rcases infix_of_not_mem_sep hmem h7 with hB1 | hB2
                    · exact hB_not hB1
                    · exact hB_not hB2
                  · rw [List.infix_nil.mp hnil] at hgt; simp at hgt
                · exact hB_not hB
              · exact hR_not hR
            · exact hB_not hB
          · rw [List.infix_nil.mp hnil] at hgt; simp at hgt
        · exact hB_not hB
      · exact hB_not hB

/-! ### Exact `2r` Palindromic Prefixes `P r j` of `R r` -/

/-- The `2r` nonempty palindromic prefixes of `R r` (`0 ≤ j < 2r`):
    `[1], [1,2,1], B 2, A 3, B 3, ..., A r, B r, R r`. -/
def P (r j : ℕ) : List ℕ :=
  if j = 0 then [1]
  else if j = 1 then [1, 2, 1]
  else if j = 2 * r - 1 then R r
  else if j % 2 = 0 then B (j / 2 + 1)
  else A (j / 2 + 2)

lemma P_zero (r : ℕ) : P r 0 = [1] := by simp [P]

lemma P_one {r : ℕ} (hr : 2 ≤ r) : P r 1 = [1, 2, 1] := by simp [P]

lemma P_last {r : ℕ} (hr : 2 ≤ r) : P r (2 * r - 1) = R r := by
  have h1 : 2 * r - 1 ≠ 0 := by omega
  have h2 : 2 * r - 1 ≠ 1 := by omega
  simp [P, h1, h2]

lemma P_penult {r : ℕ} (hr : 2 ≤ r) : P r (2 * r - 2) = B r := by
  have h1 : 2 * r - 2 ≠ 0 := by omega
  have h2 : 2 * r - 2 ≠ 1 := by omega
  have h3 : 2 * r - 2 ≠ 2 * r - 1 := by omega
  have h4 : (2 * r - 2) % 2 = 0 := by omega
  have h5 : (2 * r - 2) / 2 + 1 = r := by omega
  simp [P, h1, h2, h3, h4, h5]

lemma P_isPal {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) : IsPal (P r j) := by
  unfold P
  split_ifs with h0 h1 hlast heven
  · decide
  · decide
  · exact R_isPal hr
  · exact B_isPal (by omega)
  · exact A_isPal (by omega)

lemma P_prefix_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    P r j <+: P r (j + 1) := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; exact ⟨[2, 1], rfl⟩
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by
        unfold P
        have : 2 ≠ 2 * r - 1 := by omega
        simp [this]
      rw [h2, B_two]
      exact ⟨[2, 2, 1, 2, 1], rfl⟩
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def]
        exact ⟨B r, rfl⟩
      · by_cases heven : j % 2 = 0
        · have hj1_odd : (j + 1) % 2 ≠ 0 := by omega
          have hdiv : (j + 1) / 2 + 2 = (j / 2 + 1) + 1 := by omega
          have hPj : P r j = B (j / 2 + 1) := by
            unfold P
            rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos heven]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast, if_neg hj1_odd, hdiv]
          rw [hPj, hPj1, A_succ]
          exact ⟨[j / 2 + 2] ++ B (j / 2 + 1), by simp [List.append_assoc]⟩
        · have hj1_even : (j + 1) % 2 = 0 := by omega
          have hdiv : (j + 1) / 2 + 1 = j / 2 + 2 := by omega
          have hPj : P r j = A (j / 2 + 2) := by
            unfold P
            rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg heven]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast, if_pos hj1_even, hdiv]
          rw [hPj, hPj1]
          have hge : 2 ≤ j / 2 + 1 := by omega
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ hge]
          exact ⟨[j / 2 + 2, j / 2 + 2] ++ A (j / 2 + 2), by simp [List.append_assoc]⟩

lemma P_length_lt_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    (P r j).length < (P r (j + 1)).length := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; decide
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by unfold P; simp [show 2 ≠ 2 * r - 1 by omega]
      rw [h2, B_two]; decide
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def, List.length_append]
        have := B_length_ge_eight hr; omega
      · by_cases heven : j % 2 = 0
        · have hPj : P r j = B (j / 2 + 1) := by
            unfold P; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_left_iff.mpr (fun h => absurd heven h)]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => absurd h hlast),
                ite_eq_right_iff.mpr (fun h => by omega),
                show (j + 1) / 2 + 2 = (j / 2 + 1) + 1 by omega]
          rw [hPj, hPj1, A_succ]; simp
        · have hPj : P r j = A (j / 2 + 2) := by
            unfold P; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => absurd h heven)]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => absurd h hlast),
                ite_eq_left_iff.mpr (fun h => by omega),
                show (j + 1) / 2 + 1 = j / 2 + 2 by omega]
          rw [hPj, hPj1]
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ (by omega)]; simp

lemma P_length_step_le_two {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    (P r (j + 1)).length + 2 ≤ 2 * ((P r j).length + 2) := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; decide
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by unfold P; simp [show 2 ≠ 2 * r - 1 by omega]
      rw [h2, B_two]; decide
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def, List.length_append]; omega
      · by_cases heven : j % 2 = 0
        · have hPj : P r j = B (j / 2 + 1) := by
            unfold P; rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos heven]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast,
                if_neg (by omega), show (j + 1) / 2 + 2 = (j / 2 + 1) + 1 by omega]
          rw [hPj, hPj1, A_succ]; simp; omega
        · have hPj : P r j = A (j / 2 + 2) := by
            unfold P; rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg heven]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast,
                if_pos (by omega), show (j + 1) / 2 + 1 = j / 2 + 2 by omega]
          rw [hPj, hPj1]
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ (by omega)]; simp; omega

lemma P_prefix_R {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    P r j <+: R r := by
  have hstep : ∀ d, j + d < 2 * r → P r j <+: P r (j + d) := by
    intro d
    induction d with
    | zero => intro _; exact List.prefix_refl _
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (P_prefix_succ hr (by omega))
  have h := hstep (2 * r - 1 - j) (by omega)
  have heq : j + (2 * r - 1 - j) = 2 * r - 1 := by omega
  rw [heq, P_last hr] at h
  exact h

lemma P_mem_bounds {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) {c : ℕ} (hc : c ∈ P r j) :
    1 ≤ c ∧ c ≤ r :=
  R_mem_bounds hr ((P_prefix_R hr hj).subset hc)

lemma P_length_pos {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    0 < (P r j).length := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero]; simp
  · have hstep : ∀ d, d < 2 * r → 0 < (P r d).length := by
      intro d
      induction d with
      | zero => intro _; rw [P_zero]; simp
      | succ d ih =>
        intro hd
        have hlt := P_length_lt_succ hr hd
        have := ih (by omega)
        omega
    exact hstep j hj

lemma P_getElem_zero {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    (P r j)[0]'(P_length_pos hr hj) = 1 := by
  apply getElem_of_getElem?_eq_some
  rcases P_prefix_R hr hj with ⟨t, ht⟩
  have h1 : (R r)[0]? = some 1 := by
    rw [List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
  rw [← ht, List.getElem?_append_left (P_length_pos hr hj)] at h1
  exact h1

lemma pal_getElem?_symm {α : Type*} {u : List α} (hpal : IsPal u) {i : ℕ} (hi : i < u.length) :
    u[i]? = u[u.length - 1 - i]? := by
  have hrev : u.reverse[u.length - 1 - i]? = u[i]? := by
    rw [List.getElem?_reverse (by omega)]
    congr 1; omega
  rw [hpal] at hrev
  exact hrev.symm

/-- Exact characterization: the nonempty palindromic prefixes of `B r` (resp. `R r`)
    are precisely `P r j` for `j < 2r - 1` (resp. `j < 2r`). -/
theorem pal_prefixes_B_R {r : ℕ} (hr : 2 ≤ r) :
    (∀ u, u ≠ [] → IsPal u → u <+: B r → ∃ j < 2 * r - 1, u = P r j) ∧
    (∀ u, u ≠ [] → IsPal u → u <+: R r → ∃ j < 2 * r, u = P r j) := by
  have hpal_eq : ∀ {w u : List ℕ}, u <+: w → u.length = w.length → u = w := by
    intro w u ⟨t, ht⟩ hlen
    have : t = [] := by
      have := congrArg List.length ht; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [this] using ht
  have hpal_pref_R : ∀ m (hm : 2 ≤ m),
      (∀ u, u ≠ [] → IsPal u → u <+: B m → ∃ j < 2 * m - 1, u = P m j) →
      (∀ u, u ≠ [] → IsPal u → u <+: R m → ∃ j < 2 * m, u = P m j) := by
    intro m hm hB u hne hpal hpref
    by_cases hle : u.length ≤ (B m).length
    · have huB : u <+: B m := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take u.length) ht
        rw [List.take_left, R_def, List.take_append_of_le_length hle] at h1
        rw [h1]; exact List.take_prefix _ _
      rcases hB u hne hpal huB with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · -- u.length > (B m).length: use the unique positions of `m` (or direct check for m = 2)
      by_cases hm2 : m = 2
      · subst hm2
        -- Check directly for R 2 (length 16)
        have hlen : u.length ≤ 16 := by
          rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
          rw [R_def, B_two] at this; simp at this; omega
        have hu_eq : u = (R 2).take u.length := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take u.length) ht
          rw [List.take_left] at h1; exact h1
        have hB2_len : (B 2).length = 8 := rfl
        have h16 : u.length = 16 := by
          have hk : ∀ k ∈ List.range 17, 8 < k → ((R 2).take k).reverse = (R 2).take k → k = 16 := by
            decide
          exact hk u.length (List.mem_range.mpr (by omega)) (by omega) (hu_eq ▸ hpal)
        refine ⟨3, by omega, ?_⟩
        rw [P_last (by omega)]
        exact hpal_eq hpref (by rw [R_def, B_two]; simp; omega)
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm' : 2 ≤ m' := by omega
        set L := (B m').length
        have hBlen : (B (m' + 1)).length = 4 * L + 4 := by
          rw [B_succ hm', A_succ]; simp [L]; omega
        have hRlen : (R (m' + 1)).length = 8 * L + 8 := by
          rw [R_def, List.length_append, hBlen]; omega
        have hule : u.length ≤ 8 * L + 8 := by
          rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
          rw [List.length_append, hRlen] at this; omega
        -- Since u.length > 4L + 4, u contains indices 2L+1 and 2L+2 (both equal to m'+1)
        -- By palindrome symmetry, u[u.length - 1 - (2L+1)] and u[u.length - 1 - (2L+2)] are m'+1!
        have hget_u : ∀ i, i < u.length → u[i]? = (R (m' + 1))[i]? := by
          intro i hi
          rcases hpref with ⟨t, ht⟩
          rw [← ht, List.getElem?_append_left hi]
        have hmir : ∀ i, i < u.length → (R (m' + 1))[i]? = (R (m' + 1))[u.length - 1 - i]? := by
          intro i hi
          rw [← hget_u i hi, ← hget_u (u.length - 1 - i) (by omega)]
          exact pal_getElem?_symm hpal hi
        have h1 := (R_succ_getElem?_eq_iff hm' (x := u.length - 1 - (2 * L + 1)) (by omega)).mp
          (by rw [← hmir (2 * L + 1) (by omega), R_succ_getElem?_eq_iff hm' (by omega)]; unfold isRIdx; omega)
        have h2 := (R_succ_getElem?_eq_iff hm' (x := u.length - 1 - (2 * L + 2)) (by omega)).mp
          (by rw [← hmir (2 * L + 2) (by omega), R_succ_getElem?_eq_iff hm' (by omega)]; unfold isRIdx; omega)
        have hL8 := B_length_ge_eight hm'
        have hu_full : u.length = 8 * L + 8 := by
          unfold isRIdx at h1 h2; omega
        refine ⟨2 * (m' + 1) - 1, by omega, ?_⟩
        rw [P_last (by omega)]
        exact hpal_eq hpref (by omega)
  induction r, hr using Nat.le_induction with
  | base =>
    have hB2 : ∀ u, u ≠ [] → IsPal u → u <+: B 2 → ∃ j < 3, u = P 2 j := by
      intro u hne hpal hpref
      have hlen : u.length ≤ 8 := by
        rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
        rw [B_two] at this; simp at this; omega
      have hu_eq : u = (B 2).take u.length := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take u.length) ht; rw [List.take_left] at h1; exact h1
      have hpos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hne
      have hcases : u.length = 1 ∨ u.length = 3 ∨ u.length = 8 := by
        have hk : ∀ k ∈ List.range 9, 0 < k → ((B 2).take k).reverse = (B 2).take k →
            k = 1 ∨ k = 3 ∨ k = 8 := by decide
        exact hk u.length (List.mem_range.mpr (by omega)) hpos (hu_eq ▸ hpal)
      rcases hcases with h1 | h3 | h8
      · exact ⟨0, by omega, by rw [hu_eq, h1]; rfl⟩
      · exact ⟨1, by omega, by rw [hu_eq, h3]; rfl⟩
      · exact ⟨2, by omega, by rw [hu_eq, h8]; rfl⟩
    exact ⟨hB2, hpal_pref_R 2 (le_refl 2) hB2⟩
  | succ m hm ih =>
    have hBsucc : ∀ u, u ≠ [] → IsPal u → u <+: B (m + 1) → ∃ j < 2 * (m + 1) - 1, u = P (m + 1) j := by
      intro u hne hpal hpref
      set L := (B m).length
      have hBlen : (B (m + 1)).length = 4 * L + 4 := by
        rw [B_succ hm, A_succ]; simp [L]; omega
      have hprefR : u <+: R (m + 1) := hpref.trans ⟨B (m + 1), rfl⟩
      have hule : u.length ≤ 4 * L + 4 := by
        rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
        rw [List.length_append, hBlen] at this; omega
      have hP_agree : ∀ j, j < 2 * m - 1 → P (m + 1) j = P m j := by
        intro j hj
        unfold P
        have h1 : j ≠ 2 * (m + 1) - 1 := by omega
        have h2 : j ≠ 2 * m - 1 := by omega
        simp [h1, h2]
      by_cases hleL : u.length ≤ L
      · have huBm : u <+: B m := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take u.length) ht
          rw [List.take_left, B_succ hm, A_succ] at h1
          have h2 : (B m ++ [m + 1] ++ B m ++ [m + 1, m + 1] ++ (B m ++ [m + 1] ++ B m)).take u.length =
              (B m).take u.length := by
            simp only [List.append_assoc]
            rw [List.take_append_of_le_length hleL]
          rw [h2] at h1
          rw [h1]; exact List.take_prefix _ _
        rcases ih.1 u hne hpal huBm with ⟨j, hj, rfl⟩
        exact ⟨j, by omega, (hP_agree j hj).symm⟩
      · -- u.length > L: u contains index L (value m + 1), so u[u.length - 1 - L] = m + 1!
        have hget_u : ∀ i, i < u.length → u[i]? = (R (m + 1))[i]? := by
          intro i hi
          rcases hprefR with ⟨t, ht⟩
          rw [← ht, List.getElem?_append_left hi]
        have hmir : ∀ i, i < u.length → (R (m + 1))[i]? = (R (m + 1))[u.length - 1 - i]? := by
          intro i hi
          rw [← hget_u i hi, ← hget_u (u.length - 1 - i) (by omega)]
          exact pal_getElem?_symm hpal hi
        have hRlen : (R (m + 1)).length = 8 * L + 8 := by
          rw [R_def, List.length_append, hBlen]; omega
        have h1 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - L) (by omega)).mp
          (by rw [← hmir L (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
        have hlast_ne : ¬ isRIdx L (u.length - 1) := by
          rw [← R_succ_getElem?_eq_iff hm (by omega)]
          have hm0 := hmir 0 (by omega)
          simp only [Nat.sub_zero] at hm0
          rw [← hm0, List.getElem?_eq_getElem (by omega), R_getElem_zero (by omega)]
          intro h; have := Option.some.inj h; omega
        have hcases : u.length = 2 * L + 1 ∨ u.length = 4 * L + 4 := by
          have hL8 := B_length_ge_eight hm
          have h4 : u.length = 2 * L + 1 ∨ u.length = 3 * L + 2 ∨ u.length = 3 * L + 3 ∨ u.length = 4 * L + 4 := by
            unfold isRIdx at h1 hlast_ne; omega
          rcases h4 with h | h | h | h
          · exact Or.inl h
          · exfalso
            have h2 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - (2 * L + 2)) (by omega)).mp
              (by rw [← hmir (2 * L + 2) (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
            unfold isRIdx at h2; omega
          · exfalso
            have h2 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - (2 * L + 1)) (by omega)).mp
              (by rw [← hmir (2 * L + 1) (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
            unfold isRIdx at h2; omega
          · exact Or.inr h
        rcases hcases with hA | hB
        · refine ⟨2 * m - 1, by omega, ?_⟩
          have hP_A : P (m + 1) (2 * m - 1) = A (m + 1) := by
            unfold P
            have c1 : 2 * m - 1 ≠ 0 := by omega
            have c2 : 2 * m - 1 ≠ 1 := by omega
            have c3 : 2 * m - 1 ≠ 2 * (m + 1) - 1 := by omega
            have c4 : (2 * m - 1) % 2 ≠ 0 := by omega
            have c5 : (2 * m - 1) / 2 + 2 = m + 1 := by omega
            simp [c1, c2, c3, c4, c5]
          rw [hP_A]
          have hApref : A (m + 1) <+: B (m + 1) := by
            rw [B_succ hm]; exact ⟨[m + 1, m + 1] ++ A (m + 1), by simp [List.append_assoc]⟩
          have hAlen : (A (m + 1)).length = 2 * L + 1 := by rw [A_succ]; simp [L]; omega
          rcases hpref with ⟨t1, ht1⟩
          rcases hApref with ⟨t2, ht2⟩
          have h1 := congrArg (List.take (2 * L + 1)) (ht1.trans ht2.symm)
          rw [← hA, List.take_left, hA, ← hAlen, List.take_left] at h1
          exact h1
        · refine ⟨2 * m, by omega, ?_⟩
          have hP_B : P (m + 1) (2 * m) = B (m + 1) := by
            have := P_penult (r := m + 1) (by omega)
            simpa [show 2 * (m + 1) - 2 = 2 * m by omega] using this
          rw [hP_B]
          exact hpal_eq hpref (by omega)
    exact ⟨hBsucc, hpal_pref_R (m + 1) (by omega) hBsucc⟩

/-! ## Section 4: The Morphism `σ_k`, Coding `π_d`, Words `M r n`, `F r n`, and `w_odd r` -/

/-- Involution `τ` on `ℕ` fixing `0`, swapping `{1..r}` with `{r+1..2r}`, and fixing `> 2r`.
    Defining it globally makes `tau r` an unconditional involution on `ℕ`. -/
def tau (r c : ℕ) : ℕ :=
  if c = 0 then 0 else if c ≤ r then c + r else if c ≤ 2 * r then c - r else c

lemma tau_zero (r : ℕ) : tau r 0 = 0 := by simp [tau]

lemma tau_invol (r c : ℕ) : tau r (tau r c) = c := by
  unfold tau
  split_ifs <;> omega

lemma tau_injective (r : ℕ) : Function.Injective (tau r) :=
  Function.LeftInverse.injective (tau_invol r)

lemma tau_eq_zero_iff (r c : ℕ) : tau r c = 0 ↔ c = 0 := by
  unfold tau
  split_ifs <;> omega

lemma tau_lt {r c : ℕ} (hc : c < 2 * r + 1) : tau r c < 2 * r + 1 := by
  unfold tau
  split_ifs <;> omega

lemma tau_lo_to_hi {r c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) :
    r + 1 ≤ tau r c ∧ tau r c ≤ 2 * r := by
  unfold tau
  split_ifs <;> omega

lemma tau_hi_to_lo {r c : ℕ} (h1 : r + 1 ≤ c) (h2 : c ≤ 2 * r) :
    1 ≤ tau r c ∧ tau r c ≤ r := by
  unfold tau
  split_ifs <;> omega

lemma map_tau_invol (r : ℕ) (w : List ℕ) : (w.map (tau r)).map (tau r) = w := by
  rw [List.map_map]
  have h : tau r ∘ tau r = id := funext (tau_invol r)
  simp [h]

/-- Top single block `P_{2r} = R r ++ [0] ++ R r`. -/
def Ptop (r : ℕ) : List ℕ := R r ++ [0] ++ R r

/-- The `k = 2r + 1` palindromic `P`-blocks (`0 ≤ j < 2r + 1`):
    `P r 0, ..., P r (2r - 1) = R r`, and `Ptop r = R r ++ [0] ++ R r`. -/
def Pext (r j : ℕ) : List ℕ :=
  if j < 2 * r then P r j else Ptop r

/-- Double top block `P_{top2} = P_{2r} ++ [0, 0] ++ P_{2r}`. -/
def Ptop2 (r : ℕ) : List ℕ := Ptop r ++ [0, 0] ++ Ptop r

lemma Pext_lt {r j : ℕ} (hj : j < 2 * r) : Pext r j = P r j := by
  unfold Pext; exact ite_eq_left_iff.mpr (fun h => absurd hj h)

lemma Pext_top (r : ℕ) : Pext r (2 * r) = Ptop r := by
  unfold Pext; exact ite_eq_right_iff.mpr (fun h => by omega)

lemma Ptop_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (Ptop r) := by
  have h := isPal_append_reverse (R r) [0] (isPal_singleton 0)
  rwa [R_isPal hr] at h

lemma Pext_isPal {r j : ℕ} (hr : 2 ≤ r) : IsPal (Pext r j) := by
  unfold Pext
  split_ifs with h
  · exact P_isPal hr h
  · exact Ptop_isPal hr

lemma Ptop2_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (Ptop2 r) := by
  have h := isPal_append_reverse (Ptop r) [0, 0] rfl
  rwa [Ptop_isPal hr] at h

lemma Ptop_mem_lt {r c : ℕ} (hr : 2 ≤ r) (hc : c ∈ Ptop r) : c ≤ r := by
  unfold Ptop at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with (h | rfl) | h
  · exact (R_mem_bounds hr h).2
  · omega
  · exact (R_mem_bounds hr h).2

lemma Pext_mem_lt {r j c : ℕ} (hr : 2 ≤ r) (hc : c ∈ Pext r j) : c ≤ r := by
  unfold Pext at hc
  split_ifs at hc with h
  · exact (P_mem_bounds hr h hc).2
  · exact Ptop_mem_lt hr hc

lemma Pext_prefix_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    Pext r j <+: Pext r (j + 1) := by
  by_cases hlast : j + 1 < 2 * r
  · rw [Pext_lt hj, Pext_lt hlast]
    exact P_prefix_succ hr hlast
  · have hj_eq : j = 2 * r - 1 := by omega
    have hj1 : j + 1 = 2 * r := by omega
    rw [Pext_lt hj, hj1, hj_eq, P_last hr, Pext_top]
    exact ⟨[0] ++ R r, by simp [Ptop, List.append_assoc]⟩

lemma Pext_length_pos {r j : ℕ} (hr : 2 ≤ r) : 0 < (Pext r j).length := by
  unfold Pext
  split_ifs with h
  · exact P_length_pos hr h
  · unfold Ptop; simp

lemma Pext_getElem_zero {r j : ℕ} (hr : 2 ≤ r) :
    (Pext r j)[0]'(Pext_length_pos hr) = 1 := by
  apply getElem_of_getElem?_eq_some
  unfold Pext
  split_ifs with h
  · rw [List.getElem?_eq_getElem (P_length_pos hr h), P_getElem_zero hr h]
  · unfold Ptop
    have hR := R_length_ge_sixteen hr
    rw [List.getElem?_append_left (by simp),
        List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega),
        R_getElem_zero hr]

/-- Unified recursive sequence `M r n`:
    - `M r j = Pext r j` for `0 ≤ j < 2r + 1`,
    - `M r (2r + 1) = Ptop2 r`,
    - `M r (n + 1) = M r n ++ [0, 0] ++ (M r (n - (2r + 1))).map (tau r) ++ [0, 0] ++ M r n`
      for all `n ≥ 2r + 1`. -/
def M (r : ℕ) : ℕ → List ℕ
  | n =>
    if n < 2 * r + 1 then Pext r n
    else if n = 2 * r + 1 then Ptop2 r
    else
      let prev := M r (n - 1)
      let mid := (M r (n - 1 - (2 * r + 1))).map (tau r)
      prev ++ [0, 0] ++ mid ++ [0, 0] ++ prev
termination_by n => n

/-- `00`-framed recursive word `F r n = [0, 0] ++ M r n ++ [0, 0]`. -/
def F (r n : ℕ) : List ℕ := [0, 0] ++ M r n ++ [0, 0]

/-- Block length `Lval r n = (M r n).length + 2`, satisfying `Lval r (n+1) = 2 * Lval r n + Lval r (n - k)`. -/
def Lval (r n : ℕ) : ℕ := (M r n).length + 2

lemma M_lt_k {r n : ℕ} (hn : n < 2 * r + 1) : M r n = Pext r n := by
  rw [M]; exact ite_eq_left_iff.mpr (fun h => absurd hn h)

lemma M_eq_k (r : ℕ) : M r (2 * r + 1) = Ptop2 r := by
  rw [M]
  rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma M_succ_ge_k {r n : ℕ} (hn : 2 * r + 1 ≤ n) :
    M r (n + 1) = M r n ++ [0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n := by
  conv_lhs => rw [M]
  rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
  simp

lemma M_isPal {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsPal (M r n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n < 2 * r + 1
    · rw [M_lt_k h1]; exact Pext_isPal hr
    · by_cases h2 : n = 2 * r + 1
      · rw [h2, M_eq_k]; exact Ptop2_isPal hr
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [M_succ_ge_k (by omega)]
        have hp := ih m (by omega)
        have hmid : IsPal ([0, 0] ++ (M r (m - (2 * r + 1))).map (tau r) ++ [0, 0]) := by
          have h := isPal_append_reverse [0, 0] ((M r (m - (2 * r + 1))).map (tau r))
            (isPal_map (tau r) (ih (m - (2 * r + 1)) (by omega)))
          simpa using h
        have h := isPal_append_reverse (M r m)
          ([0, 0] ++ (M r (m - (2 * r + 1))).map (tau r) ++ [0, 0]) hmid
        rw [hp] at h
        simpa [List.append_assoc] using h

lemma F_isPal {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsPal (F r n) := by
  have h := isPal_append_reverse [0, 0] (M r n) (M_isPal hr n)
  simpa [F] using h

lemma M_mem_lt {r : ℕ} (hr : 2 ≤ r) (n : ℕ) {c : ℕ} (hc : c ∈ M r n) : c < 2 * r + 1 := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h1 : n < 2 * r + 1
    · rw [M_lt_k h1] at hc
      have := Pext_mem_lt hr hc; omega
    · by_cases h2 : n = 2 * r + 1
      · rw [h2, M_eq_k] at hc
        unfold Ptop2 at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (h | (rfl | rfl)) | h
        · have := Ptop_mem_lt hr h; omega
        · omega
        · omega
        · have := Ptop_mem_lt hr h; omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [M_succ_ge_k (by omega)] at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
        rcases hc with ((((h | (rfl | rfl)) | ⟨d, hd, rfl⟩) | (rfl | rfl)) | h)
        · exact ih m (by omega) h
        · omega
        · omega
        · exact tau_lt (ih (m - (2 * r + 1)) (by omega) hd)
        · omega
        · omega
        · exact ih m (by omega) h

lemma M_prefix_succ {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : M r n <+: M r (n + 1) := by
  by_cases h1 : n < 2 * r
  · rw [M_lt_k (by omega), M_lt_k (by omega)]
    exact Pext_prefix_succ hr h1
  · by_cases h2 : n = 2 * r
    · rw [h2, M_lt_k (by omega), Pext_top, M_eq_k]
      exact ⟨[0, 0] ++ Ptop r, by simp [Ptop2, List.append_assoc]⟩
    · rw [M_succ_ge_k (by omega)]
      exact ⟨[0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n,
        by simp [List.append_assoc]⟩

lemma M_prefix_le {r : ℕ} (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) : M r a <+: M r b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (M_prefix_succ hr m)

lemma M_suffix_le {r : ℕ} (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) : M r a <:+ M r b := by
  rcases M_prefix_le hr hab with ⟨t, ht⟩
  refine ⟨t.reverse, ?_⟩
  have h := congrArg List.reverse ht
  rw [List.reverse_append, M_isPal hr a, M_isPal hr b] at h
  exact h

lemma M_length_pos {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : 0 < (M r n).length := by
  rcases M_prefix_le hr (Nat.zero_le n) with ⟨t, ht⟩
  have h0 : 0 < (M r 0).length := by rw [M_lt_k (by omega)]; exact Pext_length_pos hr
  have := congrArg List.length ht; rw [List.length_append] at this; omega

lemma M_getElem_zero {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (M r n)[0]'(M_length_pos hr n) = 1 := by
  apply getElem_of_getElem?_eq_some
  rcases M_prefix_le hr (Nat.zero_le n) with ⟨t, ht⟩
  rw [← ht, List.getElem?_append_left (M_length_pos hr 0),
      List.getElem?_eq_getElem (M_length_pos hr 0)]
  have h0 : M r 0 = [1] := by rw [M_lt_k (by omega), Pext_lt (by omega), P_zero]
  simp [h0]

lemma M_getElem_last {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (M r n)[(M r n).length - 1]'(by have := M_length_pos hr n; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  have hsym := pal_getElem?_symm (M_isPal hr n) (M_length_pos hr n)
  simp only [Nat.sub_zero] at hsym
  rw [← hsym, List.getElem?_eq_getElem (M_length_pos hr n), M_getElem_zero hr n]

lemma Lval_zero {r : ℕ} (hr : 2 ≤ r) : Lval r 0 = 3 := by
  unfold Lval
  rw [M_lt_k (by omega), Pext_lt (by omega), P_zero]
  rfl

lemma Lval_top {r : ℕ} (hr : 2 ≤ r) : Lval r (2 * r) = 2 * (R r).length + 3 := by
  unfold Lval
  rw [M_lt_k (by omega), Pext_top]
  unfold Ptop; simp; omega

lemma Lval_k (r : ℕ) : Lval r (2 * r + 1) = 4 * (R r).length + 6 := by
  unfold Lval
  rw [M_eq_k]
  unfold Ptop2 Ptop; simp; omega

lemma Lval_succ_ge_k {r n : ℕ} (hn : 2 * r + 1 ≤ n) :
    Lval r (n + 1) = 2 * Lval r n + Lval r (n - (2 * r + 1)) := by
  unfold Lval
  rw [M_succ_ge_k hn]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

lemma Lval_le_three_mul_pow {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ 2 * r + 1) :
    Lval r j ≤ 3 * 2 ^ j := by
  induction j with
  | zero => rw [Lval_zero hr]; norm_num
  | succ m ih =>
    have ihm := ih (by omega)
    rw [pow_succ]
    by_cases h1 : m + 1 < 2 * r
    · have hstep := P_length_step_le_two hr h1
      have hm : Lval r m = (P r m).length + 2 := by
        unfold Lval; rw [M_lt_k (by omega), Pext_lt (by omega)]
      have hm1 : Lval r (m + 1) = (P r (m + 1)).length + 2 := by
        unfold Lval; rw [M_lt_k (by omega), Pext_lt h1]
      omega
    · by_cases h2 : m + 1 = 2 * r
      · have hm : m = 2 * r - 1 := by omega
        have hLm : Lval r m = (R r).length + 2 := by
          unfold Lval; rw [M_lt_k (by omega), Pext_lt (by omega), hm, P_last hr]
        rw [h2, Lval_top hr]
        nlinarith
      · have h3 : m + 1 = 2 * r + 1 := by omega
        have hm : m = 2 * r := by omega
        rw [h3, Lval_k]
        rw [hm, Lval_top hr] at ihm
        rw [hm]
        nlinarith

lemma Lval_ge_pow_mul {r n : ℕ} (hn : 2 * r + 1 ≤ n) (d : ℕ) :
    2 ^ d * Lval r n ≤ Lval r (n + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := Lval_succ_ge_k (r := r) (n := n + d) (by omega)
    rw [show n + (d + 1) = (n + d) + 1 by omega, hstep, pow_succ]
    nlinarith

lemma Lval_shift_k_ge_16 {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    16 * Lval r n ≤ Lval r (n + (2 * r + 1)) := by
  by_cases hn : n ≤ 2 * r + 1
  · have h1 := Lval_le_three_mul_pow hr hn
    have h2 := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) n
    rw [Nat.add_comm (2 * r + 1) n] at h2
    have hLk : 70 ≤ Lval r (2 * r + 1) := by
      rw [Lval_k]; have := R_length_ge_sixteen hr; omega
    have h3 : 48 * 2 ^ n ≤ 2 ^ n * Lval r (2 * r + 1) := by
      have : 48 ≤ Lval r (2 * r + 1) := by omega
      calc 48 * 2 ^ n = 2 ^ n * 48 := Nat.mul_comm _ _
        _ ≤ 2 ^ n * Lval r (2 * r + 1) := Nat.mul_le_mul_left _ this
    nlinarith
  · have h2 := Lval_ge_pow_mul (r := r) (n := n) (by omega) (2 * r + 1)
    have hpow : 32 ≤ 2 ^ (2 * r + 1) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 16 * Lval r n ≤ 2 ^ (2 * r + 1) * Lval r n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

lemma M_length_ge_id {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : n + 1 ≤ (M r (2 * r + 1 + n)).length := by
  have h1 := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) n
  have hLk : 70 ≤ Lval r (2 * r + 1) := by
    rw [Lval_k]; have := R_length_ge_sixteen hr; omega
  have h2n : ∀ m, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ]; omega
  have hmul : (n + 1) * 70 ≤ 2 ^ n * Lval r (2 * r + 1) :=
    Nat.mul_le_mul (h2n n) hLk
  unfold Lval at h1 hLk hmul
  nlinarith

/-! ### The `(2k + 2)`-Letter Primitive Palindromic Morphism `σ_k` and Coding `π_d` -/

/-- Symbolic alphabet `𝒜_k = {A, B, β_0, ..., β_{k-1}, α_0, ..., α_{k-1}}`. -/
inductive Sym (k : ℕ) where
  | A : Sym k
  | B : Sym k
  | beta : Fin k → Sym k
  | alpha : Fin k → Sym k
  deriving DecidableEq

/-- Symbolic `τ`-involution swapping `A ↔ B` and `β_j ↔ α_j`. -/
def flipSym {k : ℕ} : Sym k → Sym k
  | .A => .B
  | .B => .A
  | .beta j => .alpha j
  | .alpha j => .beta j

lemma flipSym_invol {k : ℕ} (x : Sym k) : flipSym (flipSym x) = x := by
  cases x <;> rfl

/-- Side tag: `false` for `P`-side (`A, α_j`), `true` for `Q`-side (`B, β_j`). -/
def sideSym {k : ℕ} : Sym k → Bool
  | .A => false
  | .alpha _ => false
  | .B => true
  | .beta _ => true

lemma sideSym_flip {k : ℕ} (x : Sym k) : sideSym (flipSym x) = !sideSym x := by
  cases x <;> rfl

/-- Primitive palindromic morphism `σ_k` on `Sym k` (`k ≥ 1`). -/
def sigma (k : ℕ) (hk : 1 ≤ k) : Sym k → List (Sym k)
  | .A => [.A, .beta ⟨0, hk⟩, .A]
  | .B => [.B, .alpha ⟨0, hk⟩, .B]
  | .beta j => if h : j.val + 1 < k then [.beta ⟨j.val + 1, h⟩] else [.B]
  | .alpha j => if h : j.val + 1 < k then [.alpha ⟨j.val + 1, h⟩] else [.A]

def sigmaList (k : ℕ) (hk : 1 ≤ k) (w : List (Sym k)) : List (Sym k) :=
  w.flatMap (sigma k hk)

def sigmaIter (k : ℕ) (hk : 1 ≤ k) : ℕ → List (Sym k) → List (Sym k)
  | 0, w => w
  | t + 1, w => sigmaList k hk (sigmaIter k hk t w)

lemma sigmaList_append (k : ℕ) (hk : 1 ≤ k) (u v : List (Sym k)) :
    sigmaList k hk (u ++ v) = sigmaList k hk u ++ sigmaList k hk v :=
  List.flatMap_append

lemma sigmaIter_append (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (u v : List (Sym k)) :
    sigmaIter k hk t (u ++ v) = sigmaIter k hk t u ++ sigmaIter k hk t v := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [sigmaIter, ih, sigmaList_append]

lemma sigmaIter_add (k : ℕ) (hk : 1 ≤ k) (a b : ℕ) (w : List (Sym k)) :
    sigmaIter k hk (a + b) w = sigmaIter k hk a (sigmaIter k hk b w) := by
  induction a with
  | zero => simp [sigmaIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [sigmaIter, ih]

lemma sigma_flip (k : ℕ) (hk : 1 ≤ k) (x : Sym k) :
    sigma k hk (flipSym x) = (sigma k hk x).map flipSym := by
  cases x with
  | A => rfl
  | B => rfl
  | beta j =>
    simp only [flipSym, sigma]
    split_ifs <;> rfl
  | alpha j =>
    simp only [flipSym, sigma]
    split_ifs <;> rfl

lemma sigmaList_map_flip (k : ℕ) (hk : 1 ≤ k) (w : List (Sym k)) :
    sigmaList k hk (w.map flipSym) = (sigmaList k hk w).map flipSym := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sigmaList, List.flatMap_cons, List.map_append, sigma_flip]
    exact congrArg _ ih

lemma sigmaIter_map_flip (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (w : List (Sym k)) :
    sigmaIter k hk t (w.map flipSym) = (sigmaIter k hk t w).map flipSym := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [sigmaIter, ih, sigmaList_map_flip]

/-- Class-`𝒫` coding `π_d : Sym (2r + 1) → List ℕ`. -/
def piBlock (r : ℕ) : Sym (2 * r + 1) → List ℕ
  | .A => [0, 0] ++ Ptop2 r
  | .B => [0, 0] ++ (Ptop2 r).map (tau r)
  | .beta j => [0, 0] ++ (Pext r j.val).map (tau r)
  | .alpha j => [0, 0] ++ Pext r j.val

def piWord (r : ℕ) (w : List (Sym (2 * r + 1))) : List ℕ :=
  w.flatMap (piBlock r)

lemma piWord_append (r : ℕ) (u v : List (Sym (2 * r + 1))) :
    piWord r (u ++ v) = piWord r u ++ piWord r v :=
  List.flatMap_append

lemma piBlock_flip (r : ℕ) (x : Sym (2 * r + 1)) :
    piBlock r (flipSym x) = (piBlock r x).map (tau r) := by
  cases x with
  | A => simp [flipSym, piBlock, tau_zero]
  | B => simp [flipSym, piBlock, tau_zero, List.map_map, Function.comp_def, tau_invol]
  | beta j => simp [flipSym, piBlock, tau_zero, List.map_map, Function.comp_def, tau_invol]
  | alpha j => simp [flipSym, piBlock, tau_zero]

lemma piWord_map_flip (r : ℕ) (w : List (Sym (2 * r + 1))) :
    piWord r (w.map flipSym) = (piWord r w).map (tau r) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, piWord, List.flatMap_cons, List.map_append, piBlock_flip]
    exact congrArg _ ih

lemma sigmaIter_beta0_lt (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : t < k) :
    sigmaIter k hk t [.beta ⟨0, hk⟩] = [.beta ⟨t, ht⟩] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sigmaIter, ih (by omega)]
    simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, sigma]
    rw [dif_pos ht]

lemma sigmaIter_beta0_eq_k (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk k [.beta ⟨0, hk⟩] = [.B] := by
  have hstep : sigmaIter k hk ((k - 1) + 1) [.beta ⟨0, hk⟩] = [.B] := by
    rw [sigmaIter, sigmaIter_beta0_lt k hk (by omega)]
    simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, sigma]
    rw [dif_neg (by omega)]
  have h1 : (k - 1) + 1 = k := by omega
  rwa [h1] at hstep

lemma sigmaIter_beta0_ge_k (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : k ≤ t) :
    sigmaIter k hk t [.beta ⟨0, hk⟩] = sigmaIter k hk (t - k) [.B] := by
  have h1 : t = (t - k) + k := by omega
  conv_lhs => rw [h1]
  rw [sigmaIter_add, sigmaIter_beta0_eq_k]

lemma sigmaIter_A_succ (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    sigmaIter k hk (t + 1) [.A] =
      sigmaIter k hk t [.A] ++ sigmaIter k hk t [.beta ⟨0, hk⟩] ++ sigmaIter k hk t [.A] := by
  have h1 : t + 1 = t + 1 := rfl
  rw [sigmaIter_add k hk t 1 [.A]]
  have hbase : sigmaIter k hk 1 [.A] = [.A] ++ [.beta ⟨0, hk⟩] ++ [.A] := rfl
  rw [hbase, sigmaIter_append, sigmaIter_append]

/-- **Exact Morphism Identity:** For every `r ≥ 2` and `t : ℕ`,
    `π_d(σ_k^t(A)) = [0, 0] ++ M r (k + t)` and
    `π_d(σ_k^t(β_0)) = [0, 0] ++ (M r t).map (tau r)`. -/
theorem piWord_sigmaIter_A_and_beta0 (r : ℕ) :
    ∀ t, piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) = [0, 0] ++ M r (2 * r + 1 + t) ∧
         piWord r (sigmaIter (2 * r + 1) (by omega) t [.beta ⟨0, by omega⟩]) =
           [0, 0] ++ (M r t).map (tau r) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hbeta : piWord r (sigmaIter k hk t [.beta ⟨0, hk⟩]) = [0, 0] ++ (M r t).map (tau r) := by
      by_cases ht : t < k
      · rw [sigmaIter_beta0_lt k hk ht, M_lt_k ht]
        simp [piWord, piBlock]
      · rw [sigmaIter_beta0_ge_k k hk (by omega)]
        have hB : sigmaIter k hk (t - k) [.B] = (sigmaIter k hk (t - k) [.A]).map flipSym := by
          rw [← sigmaIter_map_flip]; rfl
        rw [hB, piWord_map_flip, (ih (t - k) (by omega)).1]
        have hadd : k + (t - k) = t := by omega
        rw [hadd]
        simp [tau_zero]
    refine ⟨?_, hbeta⟩
    cases t with
    | zero =>
      simp only [sigmaIter, Nat.add_zero, M_eq_k, piWord, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, piBlock]
    | succ m =>
      rw [sigmaIter_A_succ, piWord_append, piWord_append]
      rw [(ih m (by omega)).1, (ih m (by omega)).2]
      have hsucc := M_succ_ge_k (r := r) (n := k + m) (by omega)
      have hsub : k + m - (2 * r + 1) = m := by omega
      rw [show k + (m + 1) = (k + m) + 1 by omega, hsucc, hsub]
      simp [k, List.append_assoc]

lemma piWord_sigmaIter_A_F (r t : ℕ) :
    piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) ++ [0, 0] = F r (2 * r + 1 + t) := by
  rw [(piWord_sigmaIter_A_and_beta0 r t).1]; rfl

/-- The explicit infinite `(2r + 1)`-ary rich word `w_odd r = π_d(σ_k^ω(A))`. -/
def w_odd (r i : ℕ) : ℕ :=
  ([0, 0] ++ M r (2 * r + 1 + i)).getD i 0

lemma w_odd_eq_getElem {r : ℕ} (hr : 2 ≤ r) {i n : ℕ} (hi : i < ([0, 0] ++ M r n).length) :
    w_odd r i = ([0, 0] ++ M r n)[i]'hi := by
  unfold w_odd
  have hi2 : i < ([0, 0] ++ M r (2 * r + 1 + i)).length := by
    have := M_length_ge_id hr i; simp; omega
  have hgetD : ([0, 0] ++ M r (2 * r + 1 + i)).getD i 0 = ([0, 0] ++ M r (2 * r + 1 + i))[i]'hi2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl
  rw [hgetD]
  symm
  apply getElem_of_getElem?_eq_some hi
  rw [← List.getElem?_eq_getElem hi2]
  by_cases hle : n ≤ 2 * r + 1 + i
  · rcases M_prefix_le hr hle with ⟨t, ht⟩
    have hpre : ([0, 0] ++ M r n) ++ t = [0, 0] ++ M r (2 * r + 1 + i) := by
      rw [List.append_assoc, ht]
    rw [← hpre, List.getElem?_append_left hi]
  · rcases M_prefix_le hr (show 2 * r + 1 + i ≤ n by omega) with ⟨t, ht⟩
    have hpre : ([0, 0] ++ M r (2 * r + 1 + i)) ++ t = [0, 0] ++ M r n := by
      rw [List.append_assoc, ht]
    rw [← hpre, List.getElem?_append_left hi2]

lemma w_odd_lt {r : ℕ} (hr : 2 ≤ r) (i : ℕ) : w_odd r i < 2 * r + 1 := by
  have hi : i < ([0, 0] ++ M r (2 * r + 1 + i)).length := by
    have := M_length_ge_id hr i; simp; omega
  rw [w_odd_eq_getElem hr hi]
  have hmem := List.getElem_mem hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (h | h) | h
  · rw [h]; omega
  · rw [h]; omega
  · exact M_mem_lt hr _ h

lemma factor_w_odd_eq_slice {r : ℕ} (hr : 2 ≤ r) {i m n : ℕ}
    (hlen : i + m ≤ ([0, 0] ++ M r n).length) :
    factor (w_odd r) i m = (([0, 0] ++ M r n).drop i).take m := by
  have hlen' : i + m ≤ 2 + (M r n).length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  apply List.ext_getElem
  · simp only [factor_length, List.length_take, List.length_drop, List.length_append,
      List.length_cons, List.length_nil]
    omega
  · intro j h1 h2
    simp only [factor_length] at h1
    simp only [factor, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    exact w_odd_eq_getElem hr (by omega)

lemma factor_w_odd_infix_F {r : ℕ} (hr : 2 ≤ r) (i m : ℕ) :
    factor (w_odd r) i m <:+: F r (2 * r + 1 + (i + m)) := by
  have hlen : i + m ≤ ([0, 0] ++ M r (2 * r + 1 + (i + m))).length := by
    have := M_length_ge_id hr (i + m); simp; omega
  rw [factor_w_odd_eq_slice hr hlen]
  have h1 : (([0, 0] ++ M r (2 * r + 1 + (i + m))).drop i).take m <:+:
      [0, 0] ++ M r (2 * r + 1 + (i + m)) :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  exact h1.trans ⟨[], [0, 0], by simp [F]⟩

lemma factor_w_odd_prefix_pi {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    factor (w_odd r) 0 (piWord r (sigmaIter (2 * r + 1) (by omega) t [.A])).length =
      piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) := by
  rw [(piWord_sigmaIter_A_and_beta0 r t).1]
  rw [factor_w_odd_eq_slice hr (n := 2 * r + 1 + t) (by simp)]
  simp

/-! ## Section 5: `00`-Block Parsing, `ValidZ` Invariants, and Lemma 2 Desubstitution -/

/-- Elementary `00`-delimited block: `(false, j)` for `Pext r j`, `(true, j)` for `τ(Pext r j)`. -/
abbrev ElemBlock (k : ℕ) := Bool × Fin k

def blockWord (r : ℕ) (b : ElemBlock (2 * r + 1)) : List ℕ :=
  if b.1 then (Pext r b.2.val).map (tau r) else Pext r b.2.val

def renderBlocks (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) : List ℕ :=
  bs.flatMap (fun b => [0, 0] ++ blockWord r b)

def blockPos (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) : ℕ :=
  (renderBlocks r (bs.take t)).length

lemma renderBlocks_nil (r : ℕ) : renderBlocks r [] = [] := rfl

lemma renderBlocks_cons (r : ℕ) (b : ElemBlock (2 * r + 1)) (bs : List (ElemBlock (2 * r + 1))) :
    renderBlocks r (b :: bs) = [0, 0] ++ blockWord r b ++ renderBlocks r bs := by
  simp [renderBlocks, List.append_assoc]

lemma renderBlocks_append (r : ℕ) (bs₁ bs₂ : List (ElemBlock (2 * r + 1))) :
    renderBlocks r (bs₁ ++ bs₂) = renderBlocks r bs₁ ++ renderBlocks r bs₂ :=
  List.flatMap_append

lemma blockWord_isPal {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    IsPal (blockWord r b) := by
  unfold blockWord
  split_ifs
  · exact isPal_map (tau r) (Pext_isPal hr)
  · exact Pext_isPal hr

lemma blockWord_length_pos {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    0 < (blockWord r b).length := by
  unfold blockWord
  split_ifs <;> simp [Pext_length_pos hr]

lemma blockWord_getElem_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[0]'(blockWord_length_pos hr b) = if b.1 then r + 1 else 1 := by
  apply getElem_of_getElem?_eq_some
  unfold blockWord
  split_ifs with h
  · rw [List.getElem?_map, List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]
    simp [tau]; split_ifs <;> omega
  · rw [List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]

lemma blockWord_getElem_last {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[(blockWord r b).length - 1]'(by have := blockWord_length_pos hr b; omega) =
      if b.1 then r + 1 else 1 := by
  apply getElem_of_getElem?_eq_some
  have hsym := pal_getElem?_symm (blockWord_isPal hr b) (blockWord_length_pos hr b)
  simp only [Nat.sub_zero] at hsym
  rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr b), blockWord_getElem_zero hr b]

lemma blockWord_first_ne_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[0]'(blockWord_length_pos hr b) ≠ 0 := by
  rw [blockWord_getElem_zero hr b]; split_ifs <;> omega

lemma blockWord_last_ne_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[(blockWord r b).length - 1]'(by have := blockWord_length_pos hr b; omega) ≠ 0 := by
  rw [blockWord_getElem_last hr b]; split_ifs <;> omega

lemma Pext_no_zero_zero {r j : ℕ} (hr : 2 ≤ r) : ¬ ([0, 0] <:+: Pext r j) := by
  unfold Pext
  split_ifs with h
  · intro hinf
    have h0 : 0 ∈ P r j := hinf.subset (by simp)
    have := P_mem_bounds hr h h0; omega
  · rintro ⟨s, t, hst⟩
    have hget : ∀ i, (Ptop r)[i]? = some 0 → i = (R r).length := by
      intro i hi
      unfold Ptop at hi
      have hnot : ∀ m, (R r)[m]? ≠ some 0 := fun m hm =>
        zero_not_mem_R hr (List.mem_of_getElem? hm)
      by_cases h1 : i < (R r).length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1] at hi
        exact absurd hi (hnot i)
      · by_cases h2 : i = (R r).length
        · exact h2
        · rw [List.getElem?_append_right (by simp; omega)] at hi
          exact absurd hi (hnot _)
    have g1 : (Ptop r)[s.length]? = some 0 := by
      rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]; simp
    have g2 : (Ptop r)[s.length + 1]? = some 0 := by
      rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
      have : s.length + 1 - s.length = 1 := by omega
      simp [this]
    have e1 := hget _ g1
    have e2 := hget _ g2
    omega

lemma blockWord_no_zero_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    ¬ ([0, 0] <:+: blockWord r b) := by
  unfold blockWord
  split_ifs with h
  · rintro ⟨s, t, hst⟩
    have h1 := congrArg (List.map (tau r)) hst
    simp only [List.map_append, List.map_cons, List.map_nil, tau_zero, map_tau_invol] at h1
    exact Pext_no_zero_zero hr ⟨s.map (tau r), t.map (tau r), h1⟩
  · exact Pext_no_zero_zero hr

lemma Pext_length_lt_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    (Pext r j).length < (Pext r (j + 1)).length := by
  by_cases h1 : j + 1 < 2 * r
  · rw [Pext_lt hj, Pext_lt h1]; exact P_length_lt_succ hr h1
  · have hj_eq : j = 2 * r - 1 := by omega
    have hj1 : j + 1 = 2 * r := by omega
    rw [Pext_lt hj, hj1, hj_eq, P_last hr, Pext_top]
    unfold Ptop; simp

lemma flatMap_getElem?_at {α β : Type*} (f : α → List β) (z : List α)
    {t : ℕ} (ht : t < z.length) {d : ℕ} (hd : d < (f (z[t]'ht)).length) :
    (z.flatMap f)[((z.take t).flatMap f).length + d]? = some ((f (z[t]'ht))[d]'hd) := by
  have hsp : z.flatMap f = (z.take t).flatMap f ++ f (z[t]'ht) ++ (z.drop (t + 1)).flatMap f := by
    have h1 : z = z.take t ++ [z[t]'ht] ++ z.drop (t + 1) := by
      rw [← List.take_succ_eq_append_getElem ht, List.take_append_drop]
    have h2 := congrArg (List.flatMap f) h1
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at h2
    exact h2
  rw [hsp, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hd, List.getElem?_eq_getElem hd]

lemma Pext_length_strictMono {r : ℕ} (hr : 2 ≤ r) {i j : ℕ} (hij : i < j) (hj : j < 2 * r + 1) :
    (Pext r i).length < (Pext r j).length := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; exact Pext_length_lt_succ hr (by omega)
    · exact (ih (by omega) (by omega)).trans (Pext_length_lt_succ hr (by omega))

lemma blockWord_injective {r : ℕ} (hr : 2 ≤ r) {b₁ b₂ : ElemBlock (2 * r + 1)}
    (h : blockWord r b₁ = blockWord r b₂) : b₁ = b₂ := by
  have hb1 : b₁.1 = b₂.1 := by
    have h0 : (blockWord r b₁)[0]? = (blockWord r b₂)[0]? := by rw [h]
    rw [List.getElem?_eq_getElem (blockWord_length_pos hr b₁),
        List.getElem?_eq_getElem (blockWord_length_pos hr b₂),
        blockWord_getElem_zero hr b₁, blockWord_getElem_zero hr b₂] at h0
    have heq := Option.some.inj h0
    cases h1 : b₁.1 <;> cases h2 : b₂.1 <;> simp [h1, h2] at heq ⊢ <;> omega
  have hlen : (Pext r b₁.2.val).length = (Pext r b₂.2.val).length := by
    have := congrArg List.length h
    unfold blockWord at this
    cases h1 : b₁.1 <;> cases h2 : b₂.1 <;> simp [h1, h2] at hb1 this ⊢ <;> exact this
  have hb2 : b₁.2 = b₂.2 := by
    apply Fin.ext
    rcases lt_trichotomy b₁.2.val b₂.2.val with hlt | heq | hgt
    · exact absurd hlen (ne_of_lt (Pext_length_strictMono hr hlt b₂.2.isLt))
    · exact heq
    · exact absurd hlen (ne_of_gt (Pext_length_strictMono hr hgt b₁.2.isLt))
  exact Prod.ext hb1 hb2

lemma blockPos_zero (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) :
    blockPos r bs 0 = 0 := rfl

lemma blockPos_cons_succ (r : ℕ) (b : ElemBlock (2 * r + 1)) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) :
    blockPos r (b :: bs) (t + 1) = 2 + (blockWord r b).length + blockPos r bs t := by
  unfold blockPos
  simp only [List.take_succ_cons, renderBlocks_cons, List.length_append, List.length_cons, List.length_nil]

lemma blockPos_succ (r : ℕ) {bs : List (ElemBlock (2 * r + 1))} {t : ℕ} (ht : t < bs.length) :
    blockPos r bs (t + 1) = blockPos r bs t + 2 + (blockWord r (bs[t]'ht)).length := by
  unfold blockPos
  rw [List.take_succ_eq_append_getElem ht, renderBlocks_append, renderBlocks_cons, renderBlocks_nil,
      List.length_append, List.length_append, List.length_append]
  simp; omega

lemma blockPos_le_length (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) :
    blockPos r bs t ≤ (renderBlocks r bs).length := by
  unfold blockPos
  have h : bs.take t ++ bs.drop t = bs := List.take_append_drop t bs
  have h1 := congrArg (fun x => (renderBlocks r x).length) h
  rw [renderBlocks_append, List.length_append] at h1
  omega

lemma blockPos_last (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) :
    blockPos r bs bs.length = (renderBlocks r bs).length := by
  unfold blockPos; simp

lemma blockPos_strictMono {r : ℕ} (hr : 2 ≤ r) (bs : List (ElemBlock (2 * r + 1)))
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2 : t₂ ≤ bs.length) :
    blockPos r bs t₁ < blockPos r bs t₂ := by
  induction bs generalizing t₁ t₂ with
  | nil => simp at h2; omega
  | cons b bs ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' =>
      cases t₁ with
      | zero =>
        rw [blockPos_zero, blockPos_cons_succ]; omega
      | succ t₁' =>
        rw [blockPos_cons_succ, blockPos_cons_succ]
        have hlt := ih (t₁ := t₁') (t₂ := t₂') (by omega) (by simp at h2; omega)
        omega

/-- **Unique `00`-Boundary Characterization:** `[0, 0]` occurs at index `i` in
    `renderBlocks r bs ++ [0, 0]` if and only if `i = blockPos r bs t` for some `t ≤ bs.length`. -/
theorem renderBlocks_zero_zero_iff {r : ℕ} (hr : 2 ≤ r) (bs : List (ElemBlock (2 * r + 1))) (i : ℕ) :
    ((renderBlocks r bs ++ [0, 0])[i]? = some 0 ∧
     (renderBlocks r bs ++ [0, 0])[i + 1]? = some 0) ↔
    ∃ t ≤ bs.length, i = blockPos r bs t := by
  induction bs generalizing i with
  | nil =>
    simp only [renderBlocks_nil, List.nil_append, List.length_nil, Nat.le_zero, exists_eq_left,
      blockPos_zero]
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero => simp
      | succ i'' => simp
  | cons b bs ih =>
    rw [renderBlocks_cons]
    set L := (blockWord r b).length
    have hL : 0 < L := blockWord_length_pos hr b
    have hrew : [0, 0] ++ blockWord r b ++ renderBlocks r bs ++ [0, 0] =
        ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]) := by
      simp [List.append_assoc]
    rw [hrew]
    by_cases h0 : i = 0
    · subst h0
      simp only [List.getElem?_append_left (by simp : 0 < ([0, 0] ++ blockWord r b).length),
        List.getElem?_append_left (by simp : 1 < ([0, 0] ++ blockWord r b).length)]
      constructor
      · intro _; exact ⟨0, Nat.zero_le _, rfl⟩
      · intro _; simp
    · by_cases h1 : i = 1
      · subst h1
        have hget2 : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[2]? =
            some ((blockWord r b)[0]'hL) := by
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp),
              List.getElem?_eq_getElem (by omega)]
          rfl
        rw [show 1 + 1 = 2 by rfl, hget2]
        constructor
        · rintro ⟨_, h2⟩
          exact absurd (Option.some.inj h2) (blockWord_first_ne_zero hr b)
        · rintro ⟨t, _, ht⟩
          cases t with
          | zero => rw [blockPos_zero] at ht; omega
          | succ t' => rw [blockPos_cons_succ] at ht; omega
      · by_cases hmid : i + 1 < 2 + L
        · have hne : ¬ (∃ t ≤ (b :: bs).length, i = blockPos r (b :: bs) t) := by
            rintro ⟨t, _, ht⟩
            cases t with
            | zero => rw [blockPos_zero] at ht; omega
            | succ t' => rw [blockPos_cons_succ] at ht; omega
          constructor
          · rintro ⟨ha, hb⟩
            exfalso
            rw [List.getElem?_append_left (by simp [L]; omega),
                List.getElem?_append_right (by simp; omega)] at ha
            rw [List.getElem?_append_left (by simp [L]; omega),
                List.getElem?_append_right (by simp; omega)] at hb
            have hbi1 : (blockWord r b)[i - 2]? = some 0 := ha
            have hbi2 : (blockWord r b)[i - 2 + 1]? = some 0 := by
              have : i + 1 - 2 = i - 2 + 1 := by omega
              simpa [this] using hb
            apply blockWord_no_zero_zero hr b
            refine ⟨(blockWord r b).take (i - 2), (blockWord r b).drop (i - 2 + 2), ?_⟩
            have hlt1 : i - 2 < (blockWord r b).length := by omega
            have hlt2 : i - 2 + 1 < (blockWord r b).length := by omega
            have htake2 : ((blockWord r b).drop (i - 2)).take 2 = [0, 0] := by
              apply List.ext_getElem
              · simp; omega
              · intro j hj1 hj2
                simp only [List.length_cons, List.length_nil] at hj2
                have hget : (((blockWord r b).drop (i - 2)).take 2)[j]'hj1 =
                    (blockWord r b)[i - 2 + j]'(by omega) := by simp
                rw [hget]
                apply getElem_of_getElem?_eq_some
                rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
                · simpa using hbi1
                · simpa using hbi2
            calc (blockWord r b).take (i - 2) ++ [0, 0] ++ (blockWord r b).drop (i - 2 + 2)
                = (blockWord r b).take (i - 2) ++ ((blockWord r b).drop (i - 2)).take 2 ++
                    (blockWord r b).drop (i - 2 + 2) := by rw [htake2]
              _ = (blockWord r b).take (i - 2 + 2) ++ (blockWord r b).drop (i - 2 + 2) := by
                    rw [List.take_add]
              _ = blockWord r b := List.take_append_drop _ _
          · intro h; exact absurd h hne
        · by_cases hend : i = 1 + L
          · subst hend
            have hget : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[1 + L]? =
                some ((blockWord r b)[L - 1]'(by omega)) := by
              rw [List.getElem?_append_left (by simp [L]; omega),
                  List.getElem?_append_right (by simp; omega)]
              have hsub : 1 + L - ([0, 0] : List ℕ).length = L - 1 := by simp; omega
              rw [hsub, List.getElem?_eq_getElem (by omega)]
            rw [hget]
            constructor
            · rintro ⟨ha, _⟩
              exact absurd (Option.some.inj ha) (blockWord_last_ne_zero hr b)
            · rintro ⟨t, _, ht⟩
              cases t with
              | zero => rw [blockPos_zero] at ht; omega
              | succ t' => rw [blockPos_cons_succ] at ht; omega
          · have hge : 2 + L ≤ i := by omega
            have hlen_hd : ([0, 0] ++ blockWord r b).length = 2 + L := by simp [L]; omega
            have hgetA : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[i]? =
                (renderBlocks r bs ++ [0, 0])[i - (2 + L)]? := by
              rw [List.getElem?_append_right (by omega), hlen_hd]
            have hgetB : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[i + 1]? =
                (renderBlocks r bs ++ [0, 0])[i - (2 + L) + 1]? := by
              rw [List.getElem?_append_right (by omega), hlen_hd,
                  show i + 1 - (2 + L) = i - (2 + L) + 1 by omega]
            rw [hgetA, hgetB, ih (i - (2 + L))]
            constructor
            · rintro ⟨t', ht', hi'⟩
              refine ⟨t' + 1, by simp; omega, ?_⟩
              rw [blockPos_cons_succ]; omega
            · rintro ⟨t, ht, hi⟩
              cases t with
              | zero => rw [blockPos_zero] at hi; omega
              | succ t' =>
                rw [blockPos_cons_succ] at hi
                exact ⟨t', by simp at ht; omega, by omega⟩

/-- **Exact `00`-Block Infix Parsing:** If `renderBlocks r bs₁ ++ [0, 0]` occurs at offset `i`
    inside `renderBlocks r bs ++ [0, 0]`, then `i = blockPos r bs t` and `(bs.drop t).take bs₁.length = bs₁`. -/
theorem infix_renderBlocks_parse {r : ℕ} (hr : 2 ≤ r)
    {bs bs₁ : List (ElemBlock (2 * r + 1))} {preW sufW : List ℕ}
    (h : preW ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW = renderBlocks r bs ++ [0, 0]) :
    ∃ t ≤ bs.length, preW.length = blockPos r bs t ∧ (bs.drop t).take bs₁.length = bs₁ := by
  induction bs₁ generalizing preW with
  | nil =>
    have h0 : (renderBlocks r bs ++ [0, 0])[preW.length]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_nil]),
          List.getElem?_append_right (le_refl _)]; simp [renderBlocks_nil]
    have h1 : (renderBlocks r bs ++ [0, 0])[preW.length + 1]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_nil]),
          List.getElem?_append_right (by omega)]
      have : preW.length + 1 - preW.length = 1 := by omega
      simp [renderBlocks_nil, this]
    rcases (renderBlocks_zero_zero_iff hr bs preW.length).mp ⟨h0, h1⟩ with ⟨t, ht, hpos⟩
    exact ⟨t, ht, hpos, by simp⟩
  | cons b bs₁ ih =>
    have h0 : (renderBlocks r bs ++ [0, 0])[preW.length]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_cons]),
          List.getElem?_append_right (le_refl _)]
      simp [renderBlocks_cons]
    have h1 : (renderBlocks r bs ++ [0, 0])[preW.length + 1]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_cons]),
          List.getElem?_append_right (by omega)]
      have : preW.length + 1 - preW.length = 1 := by omega
      simp [renderBlocks_cons, this]
    rcases (renderBlocks_zero_zero_iff hr bs preW.length).mp ⟨h0, h1⟩ with ⟨t, ht, hpos⟩
    have hnext : (preW ++ [0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
        renderBlocks r bs ++ [0, 0] := by
      simpa [renderBlocks_cons, List.append_assoc] using h
    rcases ih hnext with ⟨t', ht', hpos', htake'⟩
    have ht_lt : t < t' := by
      have hlt : blockPos r bs t < blockPos r bs t' := by
        rw [← hpos, ← hpos']; simp [List.length_append]
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (blockPos_strictMono hr bs hgt ht)
    have ht'_eq : t' = t + 1 := by
      by_contra hne
      have hlt1 : t + 1 < t' := by omega
      have hbp1 : blockPos r bs t < blockPos r bs (t + 1) :=
        blockPos_strictMono hr bs (by omega) (by omega)
      have hbp2 : blockPos r bs (t + 1) < blockPos r bs t' :=
        blockPos_strictMono hr bs hlt1 ht'
      have hzz := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (t + 1))).mpr
        ⟨t + 1, by omega, rfl⟩
      set idx := blockPos r bs (t + 1)
      have hidx_gt : preW.length < idx := by omega
      have hidx_lt : idx < preW.length + 2 + (blockWord r b).length := by
        rw [← hpos'] at hbp2
        simp only [List.length_append, List.length_cons, List.length_nil] at hbp2
        omega
      have hslice : ((renderBlocks r bs ++ [0, 0]).drop preW.length).take (2 + (blockWord r b).length) =
          [0, 0] ++ blockWord r b := by
        have hrew : preW ++ (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0] ++ sufW)) =
            renderBlocks r bs ++ [0, 0] := by simpa [List.append_assoc] using hnext
        rw [← hrew, List.drop_left]
        have hlen2 : ([0, 0] ++ blockWord r b).length = 2 + (blockWord r b).length := by simp; omega
        rw [← hlen2, List.take_left]
      have hget_sub : ∀ j, j < 2 + (blockWord r b).length →
          (renderBlocks r bs ++ [0, 0])[preW.length + j]? = ([0, 0] ++ blockWord r b)[j]? := by
        intro j hj
        have := congrArg (fun l => l[j]?) hslice
        rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at this
        exact this
      have hja : idx - preW.length < 2 + (blockWord r b).length := by omega
      have hg0 : ([0, 0] ++ blockWord r b)[idx - preW.length]? = some 0 := by
        rw [← hget_sub _ hja, show preW.length + (idx - preW.length) = idx by omega]
        exact hzz.1
      by_cases hj1 : idx - preW.length = 1
      · have hg1 : ([0, 0] ++ blockWord r b)[2]? = some 0 := by
          rw [← hget_sub 2 (by have := blockWord_length_pos hr b; omega),
              show preW.length + 2 = idx + 1 by omega]
          exact hzz.2
        rw [List.getElem?_append_right (by simp)] at hg1
        have h0' : (blockWord r b)[0]? = some 0 := by simpa using hg1
        rw [List.getElem?_eq_getElem (blockWord_length_pos hr b)] at h0'
        exact blockWord_first_ne_zero hr b (Option.some.inj h0')
      · by_cases hjlast : idx - preW.length = 1 + (blockWord r b).length
        · rw [hjlast, List.getElem?_append_right (by simp; have := blockWord_length_pos hr b; omega)] at hg0
          have hsub : 1 + (blockWord r b).length - ([0, 0] : List ℕ).length = (blockWord r b).length - 1 := by
            have := blockWord_length_pos hr b; simp; omega
          rw [hsub, List.getElem?_eq_getElem (by have := blockWord_length_pos hr b; omega)] at hg0
          exact blockWord_last_ne_zero hr b (Option.some.inj hg0)
        · have hj2 : idx - preW.length + 1 < 2 + (blockWord r b).length := by omega
          have hg1 : ([0, 0] ++ blockWord r b)[idx - preW.length + 1]? = some 0 := by
            rw [← hget_sub _ hj2, show preW.length + (idx - preW.length + 1) = idx + 1 by omega]
            exact hzz.2
          rw [List.getElem?_append_right (by simp; omega)] at hg0 hg1
          set k := idx - preW.length - 2
          have hk0 : (blockWord r b)[k]? = some 0 := by simpa [k] using hg0
          have hk1 : (blockWord r b)[k + 1]? = some 0 := by
            have : idx - preW.length - 1 = k + 1 := by omega
            have hg1' : (blockWord r b)[idx - preW.length + 1 - 2]? = some 0 := by simpa using hg1
            rw [show idx - preW.length + 1 - 2 = k + 1 by omega] at hg1'
            exact hg1'
          apply blockWord_no_zero_zero hr b
          refine ⟨(blockWord r b).take k, (blockWord r b).drop (k + 2), ?_⟩
          have htake2 : ((blockWord r b).drop k).take 2 = [0, 0] := by
            apply List.ext_getElem
            · simp; omega
            · intro j hjj1 hjj2
              simp only [List.length_cons, List.length_nil] at hjj2
              have : (((blockWord r b).drop k).take 2)[j]'hjj1 = (blockWord r b)[k + j]'(by omega) := by
                simp
              rw [this]
              apply getElem_of_getElem?_eq_some
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · simpa using hk0
              · simpa using hk1
          calc (blockWord r b).take k ++ [0, 0] ++ (blockWord r b).drop (k + 2)
              = (blockWord r b).take k ++ ((blockWord r b).drop k).take 2 ++ (blockWord r b).drop (k + 2) := by
                  rw [htake2]
            _ = (blockWord r b).take (k + 2) ++ (blockWord r b).drop (k + 2) := by rw [List.take_add]
            _ = blockWord r b := List.take_append_drop _ _
    subst ht'_eq
    have ht_lt_len : t < bs.length := by omega
    have hbt : bs[t]'ht_lt_len = b := by
      apply blockWord_injective hr
      have htake_bs : bs.take (t + 1) = bs.take t ++ [bs[t]'ht_lt_len] :=
        List.take_succ_eq_append_getElem ht_lt_len
      have hrb : renderBlocks r (bs.take (t + 1)) =
          renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len)) := by
        rw [htake_bs, renderBlocks_append, renderBlocks_cons, renderBlocks_nil, List.append_nil]
      have hdrop_bs : (renderBlocks r bs ++ [0, 0]).drop (blockPos r bs t) =
          [0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0]) := by
        have hsp : renderBlocks r bs ++ [0, 0] =
            renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++
              (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])) := by
          have hbs_eq : bs = bs.take t ++ [bs[t]'ht_lt_len] ++ bs.drop (t + 1) := by
            rw [← htake_bs, List.take_append_drop]
          calc renderBlocks r bs ++ [0, 0]
              = renderBlocks r (bs.take t ++ [bs[t]'ht_lt_len] ++ bs.drop (t + 1)) ++ [0, 0] := by rw [← hbs_eq]
            _ = renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++
                  (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])) := by
                rw [renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                simp [List.append_assoc]
        unfold blockPos
        rw [hsp, List.drop_left]
      have hdrop_pre : (renderBlocks r bs ++ [0, 0]).drop preW.length =
          [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW := by
        have hrew : renderBlocks r bs ++ [0, 0] =
            preW ++ ([0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW) := by
          simpa [List.append_assoc] using hnext.symm
        rw [hrew, List.drop_left]
      have heq_drop : [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
          [0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0]) := by
        rw [← hdrop_pre, hpos, hdrop_bs]
      have hlen_eq : (blockWord r b).length = (blockWord r (bs[t]'ht_lt_len)).length := by
        have hlen_bp : blockPos r bs (t + 1) = blockPos r bs t + (2 + (blockWord r (bs[t]'ht_lt_len)).length) := by
          unfold blockPos; rw [hrb, List.length_append]; simp; omega
        rw [← hpos, ← hpos'] at hlen_bp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_bp
        omega
      have htake_eq := congrArg (List.take (2 + (blockWord r b).length)) heq_drop
      have hl1 : ([0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW).take
          (2 + (blockWord r b).length) = [0, 0] ++ blockWord r b := by
        have hlen2 : ([0, 0] ++ blockWord r b).length = 2 + (blockWord r b).length := by simp; omega
        have hrew : [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
            ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0] ++ sufW) := by
          simp [List.append_assoc]
        rw [hrew, ← hlen2, List.take_left]
      have hl2 : ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])).take
          (2 + (blockWord r b).length) = [0, 0] ++ blockWord r (bs[t]'ht_lt_len) := by
        rw [hlen_eq]
        have hlen2 : ([0, 0] ++ blockWord r (bs[t]'ht_lt_len)).length = 2 + (blockWord r (bs[t]'ht_lt_len)).length := by
          simp; omega
        rw [← hlen2, List.take_left]
      rw [hl1, hl2] at htake_eq
      exact (List.append_right_inj [0, 0]).mp htake_eq.symm
    refine ⟨t, by omega, hpos, ?_⟩
    have hdrop_cons : bs.drop t = bs[t]'ht_lt_len :: bs.drop (t + 1) :=
      List.drop_eq_getElem_cons ht_lt_len
    rw [hdrop_cons, hbt, List.length_cons, List.take_succ_cons, htake']

/-- Any `[0, 0]`-free factor of `renderBlocks r bs ++ [0, 0]` has length `≤ 1` or lies inside
    `[0] ++ blockWord r b ++ [0]` for some `b ∈ bs`. -/
lemma factor_no_zero_zero_in_block {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))} {u : List ℕ}
    (hu : u <:+: renderBlocks r bs ++ [0, 0]) (hno : ¬ ([0, 0] <:+: u)) :
    u.length ≤ 1 ∨ ∃ b ∈ bs, u <:+: [0] ++ blockWord r b ++ [0] := by
  induction bs with
  | nil =>
    left
    rcases hu with ⟨s, t, hst⟩
    simp only [renderBlocks_nil, List.nil_append] at hst
    have hle : u.length ≤ 2 := by
      have := congrArg List.length hst; simp at this; omega
    by_contra hgt
    have hu2 : u.length = 2 := by omega
    have hs0 : s = [] := by
      have := congrArg List.length hst; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ht0 : t = [] := by
      have := congrArg List.length hst; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hs0 ht0
    simp at hst
    exact hno (hst ▸ List.infix_refl _)
  | cons b bs ih =>
    rw [renderBlocks_cons] at hu
    rcases hu with ⟨s, t, hst⟩
    have hrew : [0, 0] ++ blockWord r b ++ renderBlocks r bs ++ [0, 0] =
        ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]) := by
      simp [List.append_assoc]
    rw [hrew] at hst
    set Mlen := 2 + (blockWord r b).length
    have hlen_hd : ([0, 0] ++ blockWord r b).length = Mlen := by simp [Mlen]; omega
    by_cases hright : Mlen ≤ s.length
    · have hinf : u <:+: renderBlocks r bs ++ [0, 0] := by
        refine ⟨s.drop Mlen, t, ?_⟩
        have h1 := congrArg (List.drop Mlen) hst
        rw [← hlen_hd, List.drop_left, hlen_hd] at h1
        have h2 : (s ++ u ++ t).drop Mlen = s.drop Mlen ++ u ++ t := by
          rw [List.append_assoc, List.drop_append_of_le_length hright, List.append_assoc]
        rw [h2] at h1; exact h1
      rcases ih hinf with hlen1 | ⟨b', hb', hsub⟩
      · exact Or.inl hlen1
      · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', hsub⟩
    · by_cases hleft : s.length + u.length ≤ Mlen + 1
      · by_cases hs0 : s.length = 0
        · left
          by_contra hgt
          have hs_nil : s = [] := List.eq_nil_of_length_eq_zero hs0
          subst hs_nil
          apply hno
          refine ⟨[], u.drop 2, ?_⟩
          have hu2 : u.take 2 = [0, 0] := by
            have h1 := congrArg (List.take 2) hst
            have hl : ([] ++ u ++ t).take 2 = u.take 2 := by
              simp [List.take_append_of_le_length (show 2 ≤ u.length by omega)]
            have hr' : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0])).take 2 = [0, 0] := by
              simp [List.append_assoc]
            rw [hl, hr'] at h1; exact h1
          simp [← hu2]
        · right
          refine ⟨b, List.mem_cons_self, ?_⟩
          have htake_big : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0])).take (Mlen + 1) =
              [0, 0] ++ blockWord r b ++ [0] := by
            have hfirst : (renderBlocks r bs ++ [0, 0]).take 1 = [0] := by
              cases bs with
              | nil => rfl
              | cons b' bs' => simp [renderBlocks_cons]
            rw [List.take_append, hlen_hd, List.take_of_length_le (by omega),
                show Mlen + 1 - Mlen = 1 by omega, hfirst]
          have h1 := congrArg (List.take (Mlen + 1)) hst
          rw [htake_big] at h1
          have h2 : (s ++ u ++ t).take (Mlen + 1) = s ++ u ++ t.take (Mlen + 1 - (s.length + u.length)) := by
            rw [List.take_append, List.take_of_length_le (by simp; omega)]
            simp [List.length_append]
          rw [h2] at h1
          have hdrop1 := congrArg (List.drop 1) h1
          have hdrop_s : (s ++ u ++ t.take (Mlen + 1 - (s.length + u.length))).drop 1 =
              s.drop 1 ++ u ++ t.take (Mlen + 1 - (s.length + u.length)) := by
            rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
          rw [hdrop_s] at hdrop1
          exact ⟨s.drop 1, t.take (Mlen + 1 - (s.length + u.length)), by simpa using hdrop1⟩
      · exfalso
        apply hno
        have hzz : (renderBlocks r bs ++ [0, 0]).take 2 = [0, 0] := by
          cases bs with
          | nil => rfl
          | cons b' bs' => simp [renderBlocks_cons]
        have h1 := congrArg (fun l => (l.drop Mlen).take 2) hst
        rw [← hlen_hd, List.drop_left, hzz, hlen_hd] at h1
        have h2 : ((s ++ u ++ t).drop Mlen).take 2 = (u.drop (Mlen - s.length)).take 2 := by
          have hdrop_sut : (s ++ u ++ t).drop Mlen = u.drop (Mlen - s.length) ++ t := by
            rw [List.append_assoc, List.drop_append]
            rw [List.drop_eq_nil_of_le (by omega : s.length ≤ Mlen), List.nil_append]
            rw [List.drop_append_of_le_length (by omega)]
          rw [hdrop_sut, List.take_append_of_le_length (by simp; omega)]
        rw [h2] at h1
        refine ⟨u.take (Mlen - s.length), u.drop (Mlen - s.length + 2), ?_⟩
        calc u.take (Mlen - s.length) ++ [0, 0] ++ u.drop (Mlen - s.length + 2)
            = u.take (Mlen - s.length) ++ (u.drop (Mlen - s.length)).take 2 ++
                u.drop (Mlen - s.length + 2) := by rw [h1]
          _ = u.take (Mlen - s.length + 2) ++ u.drop (Mlen - s.length + 2) := by rw [List.take_add]
          _ = u := List.take_append_drop _ _

/-! ### Expanding `Sym k` to `ElemBlock k` and `ValidZ` Invariants -/

def expandSym (k : ℕ) (hk : 1 ≤ k) : Sym k → List (ElemBlock k)
  | .A => [(false, ⟨k - 1, by omega⟩), (false, ⟨k - 1, by omega⟩)]
  | .B => [(true, ⟨k - 1, by omega⟩), (true, ⟨k - 1, by omega⟩)]
  | .beta j => [(true, j)]
  | .alpha j => [(false, j)]

def expandWord (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : List (ElemBlock k) :=
  z.flatMap (expandSym k hk)

lemma expandWord_append (k : ℕ) (hk : 1 ≤ k) (u v : List (Sym k)) :
    expandWord k hk (u ++ v) = expandWord k hk u ++ expandWord k hk v :=
  List.flatMap_append

lemma piBlock_eq_render_expand (r : ℕ) (x : Sym (2 * r + 1)) :
    piBlock r x = renderBlocks r (expandSym (2 * r + 1) (by omega) x) := by
  cases x with
  | A =>
    simp [piBlock, expandSym, renderBlocks, blockWord, Ptop2, Pext_top, List.append_assoc]
  | B =>
    simp [piBlock, expandSym, renderBlocks, blockWord, Ptop2, Pext_top, tau_zero, List.append_assoc]
  | beta j =>
    simp [piBlock, expandSym, renderBlocks, blockWord]
  | alpha j =>
    simp [piBlock, expandSym, renderBlocks, blockWord]

lemma piWord_eq_renderBlocks (r : ℕ) (z : List (Sym (2 * r + 1))) :
    piWord r z = renderBlocks r (expandWord (2 * r + 1) (by omega) z) := by
  induction z with
  | nil => rfl
  | cons x xs ih =>
    simp only [piWord, List.flatMap_cons, expandWord, renderBlocks_append,
      piBlock_eq_render_expand]
    exact congrArg _ ih

/-- Local adjacency invariants of every word `σ_k^t(A)` and `σ_k^t(B)`. -/
structure ValidZ (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : Prop where
  nonempty : z ≠ []
  first_AB : z[0]? = some .A ∨ z[0]? = some .B
  last_AB : z[z.length - 1]? = some .A ∨ z[z.length - 1]? = some .B
  no_AA : ∀ i, ¬ (z[i]? = some .A ∧ z[i + 1]? = some .A)
  no_BB : ∀ i, ¬ (z[i]? = some .B ∧ z[i + 1]? = some .B)
  beta_flank : ∀ i j, z[i]? = some (.beta j) → 0 < i ∧ z[i - 1]? = some .A ∧ z[i + 1]? = some .A
  alpha_flank : ∀ i j, z[i]? = some (.alpha j) → 0 < i ∧ z[i - 1]? = some .B ∧ z[i + 1]? = some .B

lemma ValidZ.map_flip {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (z.map flipSym) where
  nonempty := by simpa using hz.nonempty
  first_AB := by
    rw [List.getElem?_map]
    rcases hz.first_AB with h | h <;> simp [h, flipSym]
  last_AB := by
    rw [List.length_map, List.getElem?_map]
    rcases hz.last_AB with h | h <;> simp [h, flipSym]
  no_AA := by
    intro i ⟨h1, h2⟩
    rw [List.getElem?_map] at h1 h2
    cases hzi : z[i]? with
    | none => simp [hzi] at h1
    | some x =>
      cases hz1 : z[i + 1]? with
      | none => simp [hz1] at h2
      | some y =>
        rw [hzi] at h1; rw [hz1] at h2
        have hx : x = .B := by cases x <;> simp [flipSym] at h1; rfl
        have hy : y = .B := by cases y <;> simp [flipSym] at h2; rfl
        exact hz.no_BB i ⟨hx ▸ hzi, hy ▸ hz1⟩
  no_BB := by
    intro i ⟨h1, h2⟩
    rw [List.getElem?_map] at h1 h2
    cases hzi : z[i]? with
    | none => simp [hzi] at h1
    | some x =>
      cases hz1 : z[i + 1]? with
      | none => simp [hz1] at h2
      | some y =>
        rw [hzi] at h1; rw [hz1] at h2
        have hx : x = .A := by cases x <;> simp [flipSym] at h1; rfl
        have hy : y = .A := by cases y <;> simp [flipSym] at h2; rfl
        exact hz.no_AA i ⟨hx ▸ hzi, hy ▸ hz1⟩
  beta_flank := by
    intro i j hi
    rw [List.getElem?_map] at hi
    cases hzi : z[i]? with
    | none => simp [hzi] at hi
    | some x =>
      rw [hzi] at hi
      have hx : x = .alpha j := by
        cases x with
        | alpha j' => simp [flipSym] at hi; rw [hi]
        | _ => simp [flipSym] at hi
      rcases hz.alpha_flank i j (hx ▸ hzi) with ⟨hp, hm, hn⟩
      exact ⟨hp, by rw [List.getElem?_map, hm]; rfl, by rw [List.getElem?_map, hn]; rfl⟩
  alpha_flank := by
    intro i j hi
    rw [List.getElem?_map] at hi
    cases hzi : z[i]? with
    | none => simp [hzi] at hi
    | some x =>
      rw [hzi] at hi
      have hx : x = .beta j := by
        cases x with
        | beta j' => simp [flipSym] at hi; rw [hi]
        | _ => simp [flipSym] at hi
      rcases hz.beta_flank i j (hx ▸ hzi) with ⟨hp, hm, hn⟩
      exact ⟨hp, by rw [List.getElem?_map, hm]; rfl, by rw [List.getElem?_map, hn]; rfl⟩

lemma validZ_singleton_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A] where
  nonempty := by simp
  first_AB := Or.inl rfl
  last_AB := Or.inl rfl
  no_AA := by intro i ⟨h1, h2⟩; cases i <;> simp at h1 h2
  no_BB := by intro i ⟨h1, _⟩; cases i <;> simp at h1
  beta_flank := by intro i j h; cases i <;> simp at h
  alpha_flank := by intro i j h; cases i <;> simp at h

/-- Position map of `σ_k`-images inside `sigmaList k hk z`. -/
def symPos (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) (t : ℕ) : ℕ :=
  (sigmaList k hk (z.take t)).length

lemma symPos_zero (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : symPos k hk z 0 = 0 := rfl

lemma sigma_length_pos (k : ℕ) (hk : 1 ≤ k) (x : Sym k) : 0 < (sigma k hk x).length := by
  cases x with
  | A => simp [sigma]
  | B => simp [sigma]
  | beta j => simp [sigma]; split_ifs <;> simp
  | alpha j => simp [sigma]; split_ifs <;> simp

lemma symPos_succ (k : ℕ) (hk : 1 ≤ k) {z : List (Sym k)} {t : ℕ} (ht : t < z.length) :
    symPos k hk z (t + 1) = symPos k hk z t + (sigma k hk (z[t]'ht)).length := by
  unfold symPos
  rw [List.take_succ_eq_append_getElem ht, sigmaList_append, List.length_append]
  simp [sigmaList]

lemma symPos_last (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) :
    symPos k hk z z.length = (sigmaList k hk z).length := by
  unfold symPos; simp

lemma symPos_strictMono (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k))
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2 : t₂ ≤ z.length) :
    symPos k hk z t₁ < symPos k hk z t₂ := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    have hstep : symPos k hk z m < symPos k hk z (m + 1) := by
      rw [symPos_succ k hk (by omega)]
      have := sigma_length_pos k hk (z[m]'(by omega)); omega
    by_cases h1m : t₁ = m
    · subst h1m; exact hstep
    · exact (ih (by omega) (by omega)).trans hstep

/-- Every position `i < (sigmaList k hk z).length` lies inside a unique `σ_k`-image `z[t]` at
    offset `d < (sigma k hk z[t]).length`. -/
lemma sigmaList_locate (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) {i : ℕ}
    (hi : i < (sigmaList k hk z).length) :
    ∃ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      i = symPos k hk z t + d ∧
      (sigmaList k hk z)[i]? = some ((sigma k hk (z[t]'ht))[d]'hd) := by
  induction z generalizing i with
  | nil => simp [sigmaList] at hi
  | cons x xs ih =>
    simp only [sigmaList, List.flatMap_cons, List.length_append] at hi
    by_cases h1 : i < (sigma k hk x).length
    · refine ⟨0, by simp, i, h1, by simp [symPos_zero], ?_⟩
      simp only [sigmaList, List.flatMap_cons, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
      rfl
    · have hi' : i - (sigma k hk x).length < (sigmaList k hk xs).length := by
        unfold sigmaList; omega
      rcases ih hi' with ⟨t', ht', d, hd, hpos, hget⟩
      refine ⟨t' + 1, by simp; omega, d, hd, ?_, ?_⟩
      · unfold symPos at hpos ⊢
        simp only [List.take_succ_cons, sigmaList, List.flatMap_cons, List.length_append] at hpos ⊢
        omega
      · simp only [sigmaList, List.flatMap_cons, List.getElem?_append_right (by omega : (sigma k hk x).length ≤ i)]
        exact hget

/-- `sigmaList` preserves `ValidZ`. -/
theorem validZ_sigmaList {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (sigmaList k hk z) := by
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      (sigmaList k hk z)[symPos k hk z t + d]? = some ((sigma k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (sigma k hk) z ht hd
  have hfirst_sym : ∀ (t : ℕ) (ht : t < z.length),
      (sigma k hk (z[t]'ht))[0]'(sigma_length_pos k hk _) =
        match z[t]'ht with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A := by
    intro t ht
    cases z[t]'ht with
    | A => rfl
    | B => rfl
    | beta j => simp only [sigma]; split_ifs <;> rfl
    | alpha j => simp only [sigma]; split_ifs <;> rfl
  have hlast_sym_aux : ∀ x : Sym k,
      (sigma k hk x)[(sigma k hk x).length - 1]'(by have := sigma_length_pos k hk x; omega) =
        match x with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A := by
    intro x
    cases x with
    | A => rfl
    | B => rfl
    | beta j => simp only [sigma]; split_ifs <;> rfl
    | alpha j => simp only [sigma]; split_ifs <;> rfl
  have hlast_sym : ∀ (t : ℕ) (ht : t < z.length),
      (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
        have := sigma_length_pos k hk (z[t]'ht); omega) =
        match z[t]'ht with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A :=
    fun t ht => hlast_sym_aux (z[t]'ht)
  have hz_pos : 0 < z.length := List.length_pos_iff_ne_nil.mpr hz.nonempty
  have hne : sigmaList k hk z ≠ [] := by
    intro h
    have h0 := hget_at 0 hz_pos 0 (sigma_length_pos k hk _)
    rw [h] at h0; simp at h0
  have hfirst : (sigmaList k hk z)[0]? = some .A ∨ (sigmaList k hk z)[0]? = some .B := by
    have h0 := hget_at 0 hz_pos 0 (sigma_length_pos k hk _)
    rw [symPos_zero, Nat.zero_add, hfirst_sym 0 hz_pos] at h0
    rcases hz.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hz_pos ha; rw [this] at h0; exact Or.inl h0
    · have := getElem_of_getElem?_eq_some hz_pos hb; rw [this] at h0; exact Or.inr h0
  have hlast : (sigmaList k hk z)[(sigmaList k hk z).length - 1]? = some .A ∨
      (sigmaList k hk z)[(sigmaList k hk z).length - 1]? = some .B := by
    have hlt : z.length - 1 < z.length := by omega
    have hpos : (sigmaList k hk z).length =
        symPos k hk z (z.length - 1) + (sigma k hk (z[z.length - 1]'hlt)).length := by
      have hsucc := symPos_succ k hk hlt
      rw [show z.length - 1 + 1 = z.length by omega, symPos_last] at hsucc
      exact hsucc
    have hlenp := sigma_length_pos k hk (z[z.length - 1]'hlt)
    have hlast_eq : (sigmaList k hk z).length - 1 =
        symPos k hk z (z.length - 1) + ((sigma k hk (z[z.length - 1]'hlt)).length - 1) := by omega
    rw [hlast_eq, hget_at (z.length - 1) hlt _ (by omega), hlast_sym (z.length - 1) hlt]
    rcases hz.last_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hlt ha; rw [this]; exact Or.inl rfl
    · have := getElem_of_getElem?_eq_some hlt hb; rw [this]; exact Or.inr rfl
  -- Helper: no adjacent A's
  have hno_AA : ∀ i, ¬ ((sigmaList k hk z)[i]? = some .A ∧ (sigmaList k hk z)[i + 1]? = some .A) := by
    intro i ⟨h1, h2⟩
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg1⟩
    rw [hg1] at h1
    have hA1 := Option.some.inj h1
    by_cases hd_last : d + 1 < (sigma k hk (z[t]'ht)).length
    · have hg2 := hget_at t ht (d + 1) hd_last
      rw [Nat.add_assoc, hg2] at h2
      have hA2 := Option.some.inj h2
      cases hx : z[t]'ht with
      | A =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hA1 hA2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hA1 hA2
      | B =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hA1 hA2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hA1 hA2
      | beta j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
      | alpha j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
    · have hnext_pos : symPos k hk z t + d + 1 = symPos k hk z (t + 1) := by
        rw [symPos_succ k hk ht]; omega
      rw [hnext_pos] at h2
      have ht1 : t + 1 < z.length := by
        by_contra hge
        have : symPos k hk z (t + 1) = (sigmaList k hk z).length := by
          have : t + 1 = z.length := by omega
          rw [this, symPos_last]
        rw [this, List.getElem?_eq_none (le_refl _)] at h2; simp at h2
      have hg2 := hget_at (t + 1) ht1 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero] at hg2
      rw [hg2, hfirst_sym (t + 1) ht1] at h2
      have hA2 := Option.some.inj h2
      have hd_eq : d = (sigma k hk (z[t]'ht)).length - 1 := by omega
      have hA1' : (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
          have := sigma_length_pos k hk (z[t]'ht); omega) = .A := by
        rw [← hA1]; congr 1; exact hd_eq.symm
      rw [hlast_sym t ht] at hA1'
      have hz_t : z[t]? = some .A ∨ ∃ j, z[t]? = some (.alpha j) := by
        rw [List.getElem?_eq_getElem ht]
        cases hx : z[t]'ht with
        | A => exact Or.inl rfl
        | B => rw [hx] at hA1'; simp at hA1'
        | beta j => rw [hx] at hA1'; dsimp at hA1'; split_ifs at hA1' <;> simp at hA1'
        | alpha j => exact Or.inr ⟨j, rfl⟩
      have hz_t1 : z[t + 1]? = some .A ∨ ∃ j, z[t + 1]? = some (.alpha j) := by
        rw [List.getElem?_eq_getElem ht1]
        cases hx : z[t + 1]'ht1 with
        | A => exact Or.inl rfl
        | B => rw [hx] at hA2; simp at hA2
        | beta j => rw [hx] at hA2; dsimp at hA2; split_ifs at hA2 <;> simp at hA2
        | alpha j => exact Or.inr ⟨j, rfl⟩
      rcases hz_t with hta | ⟨j, hta⟩
      · rcases hz_t1 with ht1a | ⟨j', ht1a⟩
        · exact hz.no_AA t ⟨hta, ht1a⟩
        · have := (hz.alpha_flank (t + 1) j' ht1a).2.1
          simp only [Nat.add_sub_cancel] at this
          rw [hta] at this; simp at this
      · have := (hz.alpha_flank t j hta).2.2
        rcases hz_t1 with ht1a | ⟨j', ht1a⟩
        · rw [ht1a] at this; simp at this
        · rw [ht1a] at this; simp at this
  have hbeta_flank : ∀ i j, (sigmaList k hk z)[i]? = some (.beta j) →
      0 < i ∧ (sigmaList k hk z)[i - 1]? = some .A ∧ (sigmaList k hk z)[i + 1]? = some .A := by
    intro i j hi_eq
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi_eq; simp at hi_eq
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg⟩
    rw [hg] at hi_eq
    have heq := Option.some.inj hi_eq
    cases hx : z[t]'ht with
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      have hd1 : d = 1 := by
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at heq
        · rfl
        · simp at heq
      subst hd1
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z t + 1 - 1 = symPos k hk z t + 0 by omega,
            hget_at t ht 0 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
      · rw [Nat.add_assoc, hget_at t ht 2 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
    | alpha j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq <;> simp at hd heq
    | beta j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq with hlt
      · have hd0 : d = 0 := by simp at hd; omega
        subst hd0
        have hfl := hz.beta_flank t j' (by rw [List.getElem?_eq_getElem ht, hx])
        have ht0 : 0 < t := hfl.1
        have hprev : z[t - 1]? = some .A := hfl.2.1
        have hnext : z[t + 1]? = some .A := hfl.2.2
        have ht1 : t + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnext; simp at hnext
        have htm1 : t - 1 < z.length := by omega
        have hprev_A : z[t - 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hprev
        have hnext_A : z[t + 1]'ht1 = .A := getElem_of_getElem?_eq_some ht1 hnext
        have hpos_t : symPos k hk z t = symPos k hk z (t - 1) + 3 := by
          have := symPos_succ k hk htm1
          rw [show t - 1 + 1 = t by omega, hprev_A] at this
          simpa [sigma] using this
        have hpos_t1 : symPos k hk z t + 1 = symPos k hk z (t + 1) := by
          rw [symPos_succ k hk ht, hx]; simp [sigma, hlt]
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.add_zero, show symPos k hk z t - 1 = symPos k hk z (t - 1) + 2 by omega,
              hget_at (t - 1) htm1 2 (by rw [hprev_A]; simp [sigma])]
          simp [hprev_A, sigma]
        · rw [Nat.add_zero, hpos_t1, show symPos k hk z (t + 1) = symPos k hk z (t + 1) + 0 by omega,
              hget_at (t + 1) ht1 0 (by rw [hnext_A]; simp [sigma])]
          simp [hnext_A, sigma]
      · simp at hd heq
  have hno_BB : ∀ i, ¬ ((sigmaList k hk z)[i]? = some .B ∧ (sigmaList k hk z)[i + 1]? = some .B) := by
    intro i ⟨h1, h2⟩
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg1⟩
    rw [hg1] at h1
    have hB1 := Option.some.inj h1
    by_cases hd_last : d + 1 < (sigma k hk (z[t]'ht)).length
    · have hg2 := hget_at t ht (d + 1) hd_last
      rw [Nat.add_assoc, hg2] at h2
      have hB2 := Option.some.inj h2
      cases hx : z[t]'ht with
      | A =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hB1 hB2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hB1 hB2
      | B =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hB1 hB2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hB1 hB2
      | beta j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
      | alpha j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
    · have hnext_pos : symPos k hk z t + d + 1 = symPos k hk z (t + 1) := by
        rw [symPos_succ k hk ht]; omega
      rw [hnext_pos] at h2
      have ht1 : t + 1 < z.length := by
        by_contra hge
        have : symPos k hk z (t + 1) = (sigmaList k hk z).length := by
          have : t + 1 = z.length := by omega
          rw [this, symPos_last]
        rw [this, List.getElem?_eq_none (le_refl _)] at h2; simp at h2
      have hg2 := hget_at (t + 1) ht1 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero] at hg2
      rw [hg2, hfirst_sym (t + 1) ht1] at h2
      have hB2 := Option.some.inj h2
      have hd_eq : d = (sigma k hk (z[t]'ht)).length - 1 := by omega
      have hB1' : (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
          have := sigma_length_pos k hk (z[t]'ht); omega) = .B := by
        rw [← hB1]; congr 1; exact hd_eq.symm
      rw [hlast_sym t ht] at hB1'
      have hz_t : z[t]? = some .B ∨ ∃ j, z[t]? = some (.beta j) := by
        rw [List.getElem?_eq_getElem ht]
        cases hx : z[t]'ht with
        | B => exact Or.inl rfl
        | A => rw [hx] at hB1'; simp at hB1'
        | alpha j => rw [hx] at hB1'; dsimp at hB1'; split_ifs at hB1' <;> simp at hB1'
        | beta j => exact Or.inr ⟨j, rfl⟩
      have hz_t1 : z[t + 1]? = some .B ∨ ∃ j, z[t + 1]? = some (.beta j) := by
        rw [List.getElem?_eq_getElem ht1]
        cases hx : z[t + 1]'ht1 with
        | B => exact Or.inl rfl
        | A => rw [hx] at hB2; simp at hB2
        | alpha j => rw [hx] at hB2; dsimp at hB2; split_ifs at hB2 <;> simp at hB2
        | beta j => exact Or.inr ⟨j, rfl⟩
      rcases hz_t with htb | ⟨j, htb⟩
      · rcases hz_t1 with ht1b | ⟨j', ht1b⟩
        · exact hz.no_BB t ⟨htb, ht1b⟩
        · have := (hz.beta_flank (t + 1) j' ht1b).2.1
          simp only [Nat.add_sub_cancel] at this
          rw [htb] at this; simp at this
      · have := (hz.beta_flank t j htb).2.2
        rcases hz_t1 with ht1b | ⟨j', ht1b⟩
        · rw [ht1b] at this; simp at this
        · rw [ht1b] at this; simp at this
  have halpha_flank : ∀ i j, (sigmaList k hk z)[i]? = some (.alpha j) →
      0 < i ∧ (sigmaList k hk z)[i - 1]? = some .B ∧ (sigmaList k hk z)[i + 1]? = some .B := by
    intro i j hi_eq
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi_eq; simp at hi_eq
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg⟩
    rw [hg] at hi_eq
    have heq := Option.some.inj hi_eq
    cases hx : z[t]'ht with
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      have hd1 : d = 1 := by
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at heq
        · rfl
        · simp at heq
      subst hd1
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z t + 1 - 1 = symPos k hk z t + 0 by omega,
            hget_at t ht 0 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
      · rw [Nat.add_assoc, hget_at t ht 2 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
    | beta j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq <;> simp at hd heq
    | alpha j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq with hlt
      · have hd0 : d = 0 := by simp at hd; omega
        subst hd0
        have hfl := hz.alpha_flank t j' (by rw [List.getElem?_eq_getElem ht, hx])
        have ht0 : 0 < t := hfl.1
        have hprev : z[t - 1]? = some .B := hfl.2.1
        have hnext : z[t + 1]? = some .B := hfl.2.2
        have ht1 : t + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnext; simp at hnext
        have htm1 : t - 1 < z.length := by omega
        have hprev_B : z[t - 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hprev
        have hnext_B : z[t + 1]'ht1 = .B := getElem_of_getElem?_eq_some ht1 hnext
        have hpos_t : symPos k hk z t = symPos k hk z (t - 1) + 3 := by
          have := symPos_succ k hk htm1
          rw [show t - 1 + 1 = t by omega, hprev_B] at this
          simpa [sigma] using this
        have hpos_t1 : symPos k hk z t + 1 = symPos k hk z (t + 1) := by
          rw [symPos_succ k hk ht, hx]; simp [sigma, hlt]
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.add_zero, show symPos k hk z t - 1 = symPos k hk z (t - 1) + 2 by omega,
              hget_at (t - 1) htm1 2 (by rw [hprev_B]; simp [sigma])]
          simp [hprev_B, sigma]
        · rw [Nat.add_zero, hpos_t1, show symPos k hk z (t + 1) = symPos k hk z (t + 1) + 0 by omega,
              hget_at (t + 1) ht1 0 (by rw [hnext_B]; simp [sigma])]
          simp [hnext_B, sigma]
      · simp at hd heq
  exact ⟨hne, hfirst, hlast, hno_AA, hno_BB, hbeta_flank, halpha_flank⟩

lemma validZ_sigmaIter_A (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ValidZ k hk (sigmaIter k hk t [.A]) := by
  induction t with
  | zero => exact validZ_singleton_A k hk
  | succ t ih => exact validZ_sigmaList ih

lemma validZ_sigmaIter_B (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ValidZ k hk (sigmaIter k hk t [.B]) := by
  have h : sigmaIter k hk t [.B] = (sigmaIter k hk t [.A]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rw [h]; exact (validZ_sigmaIter_A k hk t).map_flip

/-- **Exact `expandWord` Parsing:** For `ValidZ` words `u` and `z`, any occurrence of
    `expandWord u` inside `expandWord z` aligns to a `Sym`-boundary of `z`. -/
theorem expandWord_infix_parse {k : ℕ} {hk : 1 ≤ k} {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (ElemBlock k)}
    (h : pre ++ expandWord k hk u ++ suf = expandWord k hk z) :
    ∃ t ≤ z.length, pre.length = (expandWord k hk (z.take t)).length ∧
      (z.drop t).take u.length = u := by
  have hlocate : ∀ {w : List (Sym k)} {i : ℕ}, i < (expandWord k hk w).length →
      ∃ (t : ℕ) (ht : t < w.length) (d : ℕ) (hd : d < (expandSym k hk (w[t]'ht)).length),
        i = (expandWord k hk (w.take t)).length + d ∧
        (expandWord k hk w)[i]? = some ((expandSym k hk (w[t]'ht))[d]'hd) := by
    intro w
    induction w with
    | nil => intro i hi; simp [expandWord] at hi
    | cons x xs ih =>
      intro i hi
      simp only [expandWord, List.flatMap_cons, List.length_append] at hi
      by_cases h1 : i < (expandSym k hk x).length
      · refine ⟨0, by simp, i, h1, by simp [expandWord], ?_⟩
        simp only [expandWord, List.flatMap_cons, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
        rfl
      · rcases ih (show i - (expandSym k hk x).length < (expandWord k hk xs).length by
          unfold expandWord; omega) with ⟨t', ht', d, hd, hpos, hget⟩
        refine ⟨t' + 1, by simp; omega, d, hd, ?_, ?_⟩
        · simp only [expandWord, List.take_succ_cons, List.flatMap_cons, List.length_append] at hpos ⊢
          omega
        · simp only [expandWord, List.flatMap_cons, List.getElem?_append_right (by omega : (expandSym k hk x).length ≤ i)]
          exact hget
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (expandSym k hk (z[t]'ht)).length),
      (expandWord k hk z)[(expandWord k hk (z.take t)).length + d]? =
        some ((expandSym k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (expandSym k hk) z ht hd
  have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu.nonempty
  have hu_cons : u = u[0]'hu_pos :: u.drop 1 := by
    simpa [List.drop_zero] using List.drop_eq_getElem_cons hu_pos
  have heu_ge2 : 2 ≤ (expandWord k hk u).length := by
    conv_rhs => rw [hu_cons]
    simp only [expandWord, List.flatMap_cons, List.length_append]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [expandSym]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [expandSym]
  have hpre_lt : pre.length < (expandWord k hk z).length := by
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen; omega
  rcases hlocate hpre_lt with ⟨t₀, ht₀, d₀, hd₀, hpos₀, hg₀⟩
  have hu0_two : (expandWord k hk u)[0]? = (expandWord k hk u)[1]? ∧
      ((expandWord k hk u)[0]? = some (false, ⟨k - 1, by omega⟩) ∨
       (expandWord k hk u)[0]? = some (true, ⟨k - 1, by omega⟩)) := by
    conv_lhs => rw [hu_cons]
    conv_rhs => rw [hu_cons]
    simp only [expandWord, List.flatMap_cons]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [expandSym]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [expandSym]
  have hz0 : (expandWord k hk z)[pre.length]? = (expandWord k hk u)[0]? := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (le_refl _)]
    simp
  have hz1 : (expandWord k hk z)[pre.length + 1]? = (expandWord k hk u)[1]? := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have : pre.length + 1 - pre.length = 1 := by omega
    simp [this]
  have hd₀_zero : d₀ = 0 := by
    by_contra hd_ne
    -- d₀ = 1 means z[t₀] is A or B (length 2), so pre.length + 1 is start of z[t₀ + 1]!
    have hside_ne : ∀ b₁ b₂ : ElemBlock k, b₁.1 ≠ b₂.1 → b₁ ≠ b₂ := fun _ _ h heq => h (congrArg Prod.fst heq)
    have hd1 : d₀ = 1 ∧ (expandSym k hk (z[t₀]'ht₀)).length = 2 := by
      cases hx : z[t₀]'ht₀ <;> simp [hx, expandSym] at hd₀ ⊢ <;> omega
    have ht₀1 : t₀ + 1 < z.length := by
      have hlen_ep : (expandWord k hk (z.take (t₀ + 1))).length =
          (expandWord k hk (z.take t₀)).length + (expandSym k hk (z[t₀]'ht₀)).length := by
        rw [List.take_succ_eq_append_getElem ht₀, expandWord_append, List.length_append]
        simp [expandWord]
      by_contra hge
      have htz : t₀ + 1 = z.length := by omega
      have hpre1 : pre.length + 1 = (expandWord k hk z).length := by
        rw [hpos₀, hd1.1]; have := hlen_ep; rw [htz, List.take_length] at this; omega
      rw [hpre1, List.getElem?_eq_none (le_refl _)] at hz1
      rcases hu0_two.2 with h' | h' <;> rw [hu0_two.1, ← hz1] at h' <;> simp at h'
    have hnext_pos : pre.length + 1 = (expandWord k hk (z.take (t₀ + 1))).length + 0 := by
      rw [List.take_succ_eq_append_getElem ht₀, expandWord_append, List.length_append]
      have hlen_s : (expandWord k hk [z[t₀]'ht₀]).length = 2 := by
        simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hd1.2
      rw [hlen_s, Nat.add_zero]; omega
    have hg1 := hget_at (t₀ + 1) ht₀1 0 (by cases z[t₀ + 1]'ht₀1 <;> simp [expandSym])
    rw [← hnext_pos, hz1, ← hu0_two.1, ← hz0, hg₀] at hg1
    have heq := Option.some.inj hg1
    cases hx : z[t₀]'ht₀ with
    | A =>
      cases hy : z[t₀ + 1]'ht₀1 with
      | A => exact hz.no_AA t₀ ⟨by rw [List.getElem?_eq_getElem ht₀, hx], by rw [List.getElem?_eq_getElem ht₀1, hy]⟩
      | alpha j =>
        have := (hz.alpha_flank (t₀ + 1) j (by rw [List.getElem?_eq_getElem ht₀1, hy])).2.1
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem ht₀, hx] at this; simp at this
      | B => simp [hx, hy, hd1.1, expandSym] at heq
      | beta j => simp [hx, hy, hd1.1, expandSym] at heq
    | B =>
      cases hy : z[t₀ + 1]'ht₀1 with
      | B => exact hz.no_BB t₀ ⟨by rw [List.getElem?_eq_getElem ht₀, hx], by rw [List.getElem?_eq_getElem ht₀1, hy]⟩
      | beta j =>
        have := (hz.beta_flank (t₀ + 1) j (by rw [List.getElem?_eq_getElem ht₀1, hy])).2.1
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem ht₀, hx] at this; simp at this
      | A => simp [hx, hy, hd1.1, expandSym] at heq
      | alpha j => simp [hx, hy, hd1.1, expandSym] at heq
    | beta j => simp [hx, expandSym] at hd1
    | alpha j => simp [hx, expandSym] at hd1
  subst hd₀_zero
  rw [Nat.add_zero] at hpos₀
  -- Step 2: By induction on j ≤ u.length, z[t₀ + j] = u[j] and positions align!
  have hmatch : ∀ j, j ≤ u.length →
      (z.drop t₀).take j = u.take j ∧
      pre.length + (expandWord k hk (u.take j)).length = (expandWord k hk (z.take (t₀ + j))).length := by
    intro j
    induction j with
    | zero => intro _; simp [expandWord, hpos₀]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨htake_m, hpos_m⟩
      have hm_lt : m < u.length := by omega
      have hpos_lt : (expandWord k hk (z.take (t₀ + m))).length < (expandWord k hk z).length := by
        have hlen := congrArg List.length h
        have h1 : (expandWord k hk (u.take m)).length < (expandWord k hk u).length := by
          have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
            rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
          conv_rhs => rw [hsp, expandWord_append, expandWord_append]
          simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          have : 0 < (expandSym k hk (u[m]'hm_lt)).length := by cases u[m]'hm_lt <;> simp [expandSym]
          omega
        simp only [List.length_append] at hlen; omega
      have htm_lt : t₀ + m < z.length := by
        by_contra hge
        have : z.take (t₀ + m) = z := List.take_of_length_le (by omega)
        rw [this] at hpos_lt; exact lt_irrefl _ hpos_lt
      have hget_u_at : ∀ m' (hm' : m' < u.length) d' (hd' : d' < (expandSym k hk (u[m']'hm')).length),
          (expandWord k hk z)[pre.length + ((expandWord k hk (u.take m')).length + d')]? =
            some ((expandSym k hk (u[m']'hm'))[d']'hd') := by
        intro m' hm' d' hd'
        rw [← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hlt_u : (expandWord k hk (u.take m')).length + d' < (expandWord k hk u).length := by
          have hsp : u = u.take m' ++ [u[m']'hm'] ++ u.drop (m' + 1) := by
            rw [← List.take_succ_eq_append_getElem hm', List.take_append_drop]
          conv_rhs => rw [hsp, expandWord_append, expandWord_append]
          simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          omega
        rw [List.getElem?_append_left hlt_u]
        exact flatMap_getElem?_at (expandSym k hk) u hm' hd'
      have hget_u0 := hget_u_at m hm_lt 0 (by cases u[m]'hm_lt <;> simp [expandSym])
      rw [Nat.add_zero, hpos_m] at hget_u0
      have hget_z0 := hget_at (t₀ + m) htm_lt 0 (by cases z[t₀ + m]'htm_lt <;> simp [expandSym])
      rw [Nat.add_zero, hget_u0] at hget_z0
      have hb0_eq := Option.some.inj hget_z0
      have hsym_eq : z[t₀ + m]'htm_lt = u[m]'hm_lt := by
        cases hzx : z[t₀ + m]'htm_lt with
        | A =>
          cases hux : u[m]'hm_lt with
          | A => rfl
          | B => simp [hzx, hux, expandSym] at hb0_eq
          | beta j => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j =>
            exfalso
            have hfl := (hu.alpha_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .B := getElem_of_getElem?_eq_some hm1 hfl
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [expandSym])
            have hstep_u : (expandWord k hk (u.take (m + 1))).length =
                (expandWord k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, expandWord_append, List.length_append]
              simp [expandWord, hux, expandSym]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [expandSym])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, expandSym] at hg_z1
        | B =>
          cases hux : u[m]'hm_lt with
          | B => rfl
          | A => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j => simp [hzx, hux, expandSym] at hb0_eq
          | beta j =>
            exfalso
            have hfl := (hu.beta_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .A := getElem_of_getElem?_eq_some hm1 hfl
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [expandSym])
            have hstep_u : (expandWord k hk (u.take (m + 1))).length =
                (expandWord k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, expandWord_append, List.length_append]
              simp [expandWord, hux, expandSym]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [expandSym])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, expandSym] at hg_z1
        | alpha j =>
          cases hux : u[m]'hm_lt with
          | alpha j' => simp [hzx, hux, expandSym] at hb0_eq; rw [hb0_eq]
          | B => simp [hzx, hux, expandSym] at hb0_eq
          | beta j' => simp [hzx, hux, expandSym] at hb0_eq
          | A =>
            exfalso
            have hfl := (hz.alpha_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [expandSym])
            have hstep_z : (expandWord k hk (z.take (t₀ + m + 1))).length =
                (expandWord k hk (z.take (t₀ + m))).length + 1 := by
              rw [List.take_succ_eq_append_getElem htm_lt, expandWord_append, List.length_append]
              simp [expandWord, hzx, expandSym]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [expandSym])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, expandSym] at hg_z1
        | beta j =>
          cases hux : u[m]'hm_lt with
          | beta j' => simp [hzx, hux, expandSym] at hb0_eq; rw [hb0_eq]
          | A => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j' => simp [hzx, hux, expandSym] at hb0_eq
          | B =>
            exfalso
            have hfl := (hz.beta_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [expandSym])
            have hstep_z : (expandWord k hk (z.take (t₀ + m + 1))).length =
                (expandWord k hk (z.take (t₀ + m))).length + 1 := by
              rw [List.take_succ_eq_append_getElem htm_lt, expandWord_append, List.length_append]
              simp [expandWord, hzx, expandSym]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [expandSym])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, expandSym] at hg_z1
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hm_lt,
            List.take_succ_eq_append_getElem (by simp; omega : m < (z.drop t₀).length),
            htake_m, List.getElem_drop, hsym_eq]
      · rw [List.take_succ_eq_append_getElem hm_lt,
            show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            List.take_succ_eq_append_getElem htm_lt,
            expandWord_append, expandWord_append, List.length_append, List.length_append, hsym_eq]
        omega
  rcases hmatch u.length (le_refl _) with ⟨htake_full, _⟩
  exact ⟨t₀, by omega, hpos₀, by simpa using htake_full⟩

/-- **Exact `σ_k` Infix Parsing (`sigmaList_infix_parse`):** For `ValidZ` words `u` and `z`,
    any occurrence of `sigmaList u` inside `sigmaList z` aligns to a `σ_k`-boundary of `z`
    with matching preimage `(z.drop t).take u.length = u`. -/
theorem sigmaList_infix_parse {k : ℕ} {hk : 1 ≤ k} {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (Sym k)}
    (h : pre ++ sigmaList k hk u ++ suf = sigmaList k hk z) :
    ∃ t ≤ z.length, pre.length = symPos k hk z t ∧ (z.drop t).take u.length = u := by
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      (sigmaList k hk z)[symPos k hk z t + d]? = some ((sigma k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (sigma k hk) z ht hd
  have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu.nonempty
  have hu_cons : u = u[0]'hu_pos :: u.drop 1 := by
    simpa [List.drop_zero] using List.drop_eq_getElem_cons hu_pos
  have hsu_len : 3 ≤ (sigmaList k hk u).length := by
    conv_rhs => rw [hu_cons]
    simp only [sigmaList, List.flatMap_cons, List.length_append]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [sigma]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [sigma]
  have hpre1_lt : pre.length + 1 < (sigmaList k hk z).length := by
    have := congrArg List.length h; simp only [List.length_append] at this; omega
  rcases sigmaList_locate k hk z hpre1_lt with ⟨t₀, ht₀, d₀, hd₀, hpos1, hg1⟩
  have hsu1 : (sigmaList k hk z)[pre.length + 1]? =
      some (if u[0]'hu_pos = .A then Sym.beta ⟨0, hk⟩ else Sym.alpha ⟨0, hk⟩) := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have hsub1 : pre.length + 1 - pre.length = 1 := by omega
    rw [hsub1]
    have hrew : (sigmaList k hk u)[1]? =
        some (if u[0]'hu_pos = .A then Sym.beta ⟨0, hk⟩ else Sym.alpha ⟨0, hk⟩) := by
      conv_lhs => rw [hu_cons]
      simp only [sigmaList, List.flatMap_cons]
      rcases hu.first_AB with ha | hb
      · have := getElem_of_getElem?_eq_some hu_pos ha; simp [this, sigma]
      · have := getElem_of_getElem?_eq_some hu_pos hb; simp [this, sigma]
    exact hrew
  rw [hsu1] at hg1
  have hd₀_eq : d₀ = 1 := by
    have heq := Option.some.inj hg1
    cases hx : z[t₀]'ht₀ with
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd₀ heq
      rcases (show d₀ = 0 ∨ d₀ = 1 ∨ d₀ = 2 by omega) with rfl | rfl | rfl
      · split_ifs at heq <;> simp at heq
      · rfl
      · split_ifs at heq <;> simp at heq
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd₀ heq
      rcases (show d₀ = 0 ∨ d₀ = 1 ∨ d₀ = 2 by omega) with rfl | rfl | rfl
      · split_ifs at heq <;> simp at heq
      · rfl
      · split_ifs at heq <;> simp at heq
    | beta j =>
      simp only [hx, sigma] at hd₀ heq
      by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd₀ heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
    | alpha j =>
      simp only [hx, sigma] at hd₀ heq
      by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd₀ heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
  have hpos₀ : pre.length = symPos k hk z t₀ := by omega
  -- Step 2: By induction on j ≤ u.length, z[t₀ + j] = u[j] and symPos aligns!
  have hmatch : ∀ j, j ≤ u.length →
      (z.drop t₀).take j = u.take j ∧
      pre.length + (sigmaList k hk (u.take j)).length = symPos k hk z (t₀ + j) := by
    intro j
    induction j with
    | zero => intro _; simp [sigmaList, hpos₀]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨htake_m, hpos_m⟩
      have hm_lt : m < u.length := by omega
      have hpos_lt : symPos k hk z (t₀ + m) < (sigmaList k hk z).length := by
        have hlen := congrArg List.length h
        have h1 : (sigmaList k hk (u.take m)).length < (sigmaList k hk u).length := by
          have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
            rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
          conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
          simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          have := sigma_length_pos k hk (u[m]'hm_lt); omega
        simp only [List.length_append] at hlen; omega
      have htm_lt : t₀ + m < z.length := by
        by_contra hge
        have : symPos k hk z (t₀ + m) = (sigmaList k hk z).length := by
          unfold symPos; rw [List.take_of_length_le (by omega)]
        omega
      have hget_u0 : (sigmaList k hk z)[symPos k hk z (t₀ + m)]? =
          some ((sigma k hk (u[m]'hm_lt))[0]'(sigma_length_pos k hk _)) := by
        rw [← hpos_m, ← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem?_append_left (by
          have h1 : (sigmaList k hk (u.take m)).length < (sigmaList k hk u).length := by
            have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
              rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
            conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
            simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
            have := sigma_length_pos k hk (u[m]'hm_lt); omega
          exact h1)]
        simpa [sigmaList] using flatMap_getElem?_at (sigma k hk) u hm_lt (d := 0) (sigma_length_pos k hk _)
      have hget_z0 := hget_at (t₀ + m) htm_lt 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero, hget_u0] at hget_z0
      have hs0_eq := Option.some.inj hget_z0
      have hget_u_at : ∀ m' (hm' : m' < u.length) d' (hd' : d' < (sigma k hk (u[m']'hm')).length),
          (sigmaList k hk z)[pre.length + ((sigmaList k hk (u.take m')).length + d')]? =
            some ((sigma k hk (u[m']'hm'))[d']'hd') := by
        intro m' hm' d' hd'
        rw [← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hlt_u : (sigmaList k hk (u.take m')).length + d' < (sigmaList k hk u).length := by
          have hsp : u = u.take m' ++ [u[m']'hm'] ++ u.drop (m' + 1) := by
            rw [← List.take_succ_eq_append_getElem hm', List.take_append_drop]
          conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
          simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          omega
        rw [List.getElem?_append_left hlt_u]
        exact flatMap_getElem?_at (sigma k hk) u hm' hd'
      have hsym_eq : z[t₀ + m]'htm_lt = u[m]'hm_lt := by
        cases hzx : z[t₀ + m]'htm_lt with
        | A =>
          cases hux : u[m]'hm_lt with
          | A => rfl
          | B => simp [hzx, hux, sigma] at hs0_eq
          | beta j => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | alpha j =>
            exfalso
            have hfl := (hu.alpha_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .B := getElem_of_getElem?_eq_some hm1 hfl
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [sigma])
            have hstep_u : (sigmaList k hk (u.take (m + 1))).length =
                (sigmaList k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, sigmaList_append, List.length_append]
              simp [sigmaList, hux, sigma, hj_last]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [sigma])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, sigma] at hg_z1
        | B =>
          cases hux : u[m]'hm_lt with
          | B => rfl
          | A => simp [hzx, hux, sigma] at hs0_eq
          | alpha j => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | beta j =>
            exfalso
            have hfl := (hu.beta_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .A := getElem_of_getElem?_eq_some hm1 hfl
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [sigma])
            have hstep_u : (sigmaList k hk (u.take (m + 1))).length =
                (sigmaList k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, sigmaList_append, List.length_append]
              simp [sigmaList, hux, sigma, hj_last]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [sigma])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, sigma] at hg_z1
        | alpha j =>
          cases hux : u[m]'hm_lt with
          | B => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | beta j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
          | alpha j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
            · congr 1; apply Fin.ext; omega
            · congr 1; apply Fin.ext; omega
          | A =>
            exfalso
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hfl := (hz.alpha_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [sigma])
            have hstep_z : symPos k hk z (t₀ + m + 1) = symPos k hk z (t₀ + m) + 1 := by
              rw [symPos_succ k hk htm_lt, hzx]; simp [sigma, hj_last]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [sigma])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, sigma] at hg_z1
        | beta j =>
          cases hux : u[m]'hm_lt with
          | A => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | alpha j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
          | beta j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
            · congr 1; apply Fin.ext; omega
            · congr 1; apply Fin.ext; omega
          | B =>
            exfalso
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hfl := (hz.beta_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [sigma])
            have hstep_z : symPos k hk z (t₀ + m + 1) = symPos k hk z (t₀ + m) + 1 := by
              rw [symPos_succ k hk htm_lt, hzx]; simp [sigma, hj_last]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [sigma])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, sigma] at hg_z1
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hm_lt,
            List.take_succ_eq_append_getElem (by simp; omega : m < (z.drop t₀).length),
            htake_m, List.getElem_drop, hsym_eq]
      · rw [List.take_succ_eq_append_getElem hm_lt,
            show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            symPos_succ k hk htm_lt, sigmaList_append, List.length_append, hsym_eq]
        have hlen1 : (sigmaList k hk [u[m]'hm_lt]).length = (sigma k hk (u[m]'hm_lt)).length := by
          simp [sigmaList]
        rw [hlen1]; omega
  rcases hmatch u.length (le_refl _) with ⟨htake_full, _⟩
  exact ⟨t₀, by omega, hpos₀, by simpa using htake_full⟩

/-- Iterated `σ_k` infix parsing. -/
theorem sigmaIter_infix_parse {k : ℕ} {hk : 1 ≤ k} (d : ℕ) {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (Sym k)}
    (h : pre ++ sigmaIter k hk d u ++ suf = sigmaIter k hk d z) :
    ∃ t ≤ z.length, pre.length = (sigmaIter k hk d (z.take t)).length ∧
      (z.drop t).take u.length = u := by
  induction d generalizing pre suf with
  | zero =>
    simp only [sigmaIter] at h ⊢
    have hpre_le : pre.length ≤ z.length := by
      have := congrArg List.length h; simp only [List.length_append] at this; omega
    refine ⟨pre.length, hpre_le, by simp [List.length_take_of_le hpre_le], ?_⟩
    have h1 := congrArg (fun l => (l.drop pre.length).take u.length) h
    rw [List.append_assoc, List.drop_left, List.take_left] at h1
    exact h1.symm
  | succ m ih =>
    simp only [sigmaIter] at h
    have hvalid_iter : ∀ (n : ℕ) {w : List (Sym k)}, ValidZ k hk w → ValidZ k hk (sigmaIter k hk n w) := by
      intro n w hw
      induction n with
      | zero => exact hw
      | succ j ihj => exact validZ_sigmaList ihj
    have hz' : ValidZ k hk (sigmaIter k hk m z) := hvalid_iter m hz
    have hu' : ValidZ k hk (sigmaIter k hk m u) := hvalid_iter m hu
    rcases sigmaList_infix_parse hz' hu' h with ⟨t', ht', hpos', htake'⟩
    have hsp : (sigmaIter k hk m z).take t' ++ sigmaIter k hk m u ++
        (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) = sigmaIter k hk m z := by
      calc (sigmaIter k hk m z).take t' ++ sigmaIter k hk m u ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length)
          = (sigmaIter k hk m z).take t' ++ ((sigmaIter k hk m z).drop t').take (sigmaIter k hk m u).length ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) := by rw [htake']
        _ = (sigmaIter k hk m z).take (t' + (sigmaIter k hk m u).length) ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) := by rw [List.take_add]
        _ = sigmaIter k hk m z := List.take_append_drop _ _
    rcases ih hsp with ⟨t, ht, hlen_t, htake_t⟩
    have ht'_eq : t' = (sigmaIter k hk m (z.take t)).length := by
      rw [← hlen_t, List.length_take_of_le ht']
    have htake_eq : (sigmaIter k hk m z).take t' = sigmaIter k hk m (z.take t) := by
      have hpre : sigmaIter k hk m (z.take t) <+: sigmaIter k hk m z := by
        refine ⟨sigmaIter k hk m (z.drop t), ?_⟩
        rw [← sigmaIter_append, List.take_append_drop]
      rcases hpre with ⟨rest, hrest⟩
      conv_lhs => rw [← hrest, ht'_eq, List.take_left]
    refine ⟨t, ht, ?_, htake_t⟩
    rw [hpos']; unfold symPos; rw [htake_eq]; rfl

/-! ### Facts L1, L2, and `σ_k^{2k+1}(A)` Invariants -/

/-- For `t ≤ 2k`, `alpha ⟨k - 1, _⟩` does not occur in `sigmaIter k hk t [.A]`.
    More generally, every `beta j` in `Z t` has `j < t`, `B` requires `t ≥ k + 1`,
    and every `alpha j` in `Z t` has `j + k + 2 ≤ t`. -/
lemma sigmaIter_A_mem_bounds (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (∀ j, Sym.beta j ∈ sigmaIter k hk t [.A] → j.val < t) ∧
    (Sym.B ∈ sigmaIter k hk t [.A] → k + 1 ≤ t) ∧
    (∀ j, Sym.alpha j ∈ sigmaIter k hk t [.A] → j.val + k + 2 ≤ t) := by
  induction t with
  | zero =>
    refine ⟨fun j h => by simp [sigmaIter] at h,
            fun h => by simp [sigmaIter] at h,
            fun j h => by simp [sigmaIter] at h⟩
  | succ m ih =>
    rcases ih with ⟨ihb, ihB, iha⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj; rw [hxj]; simp
      | B => simp [sigma] at hxj
      | alpha j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | beta j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
          have hval : j.val = j'.val + 1 := by rw [hxj]
          have := ihb j' hx; omega
        · simp at hxj
    · intro hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj
      | B => have := ihB hx; omega
      | alpha j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | beta j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
        · have := ihb j' hx; omega
    · intro j hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj
      | B =>
        simp [sigma] at hxj
        have hval : j.val = 0 := by rw [hxj]
        have := ihB hx; omega
      | beta j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | alpha j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
          have hval : j.val = j'.val + 1 := by rw [hxj]
          have := iha j' hx; omega
        · simp at hxj

/-- **Fact L2:** In `sigmaIter k hk j [.A]` (`j ≤ k`), every `Q`-side symbol is `beta i` with `i < j`. -/
lemma sigmaIter_A_Q_level_lt (k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    Sym.B ∉ sigmaIter k hk j [.A] ∧
    ∀ i, Sym.beta i ∈ sigmaIter k hk j [.A] → i.val < j := by
  have hb := sigmaIter_A_mem_bounds k hk j
  exact ⟨fun h => by have := hb.2.1 h; omega, hb.1⟩

/-- In `sigmaIter k hk t [.A]` (`1 ≤ t ≤ 2*k + 1`), every `.A` is part of `[.A, .beta 0, .A]`,
    i.e., either followed by `[.beta 0, .A]` or preceded by `[.A, .beta 0]`. -/
lemma sigmaIter_A_every_A_in_A_beta0_A (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k + 1)
    {i : ℕ} (hi : (sigmaIter k hk t [.A])[i]? = some .A) :
    ((sigmaIter k hk t [.A])[i + 1]? = some (.beta ⟨0, hk⟩) ∧
     (sigmaIter k hk t [.A])[i + 2]? = some .A) ∨
    (2 ≤ i ∧ (sigmaIter k hk t [.A])[i - 2]? = some .A ∧
     (sigmaIter k hk t [.A])[i - 1]? = some (.beta ⟨0, hk⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [sigmaIter] at hi ⊢
  set z := sigmaIter k hk m [.A]
  have hno_alast : ∀ j : Fin k, j.val + 1 = k → Sym.alpha j ∉ z := by
    intro j hj hmem
    have := (sigmaIter_A_mem_bounds k hk m).2.2 j hmem
    omega
  have hi_lt : i < (sigmaList k hk z).length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
  rw [hg] at hi
  have heq := Option.some.inj hi
  have hget_at : ∀ d' (hd' : d' < (sigma k hk (z[p]'hp)).length),
      (sigmaList k hk z)[symPos k hk z p + d']? = some ((sigma k hk (z[p]'hp))[d']'hd') :=
    fun d' hd' => flatMap_getElem?_at (sigma k hk) z hp hd'
  cases hzp : z[p]'hp with
  | A =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · left
      refine ⟨?_, ?_⟩
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 2 (by rw [hzp]; simp [sigma])
    · simp at heq
    · right
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z p + 2 - 2 = symPos k hk z p + 0 by omega]
        simpa [hzp, sigma] using hget_at 0 (by rw [hzp]; simp [sigma])
      · rw [show symPos k hk z p + 2 - 1 = symPos k hk z p + 1 by omega]
        simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
  | B =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
  | beta j =>
    simp only [hzp, sigma] at hd heq
    split_ifs at hd heq <;> simp at hd heq
  | alpha j =>
    simp only [hzp, sigma] at hd heq
    split_ifs at hd heq with hlt
    · simp at hd heq
    · exfalso
      exact hno_alast j (by omega) (hzp ▸ List.getElem_mem hp)

/-- **Fact L1:** In `sigmaIter k hk t [.A]`, every `beta j` (`j < k`) is flanked on BOTH sides
    by `sigmaIter k hk j [.A]`, and every `alpha j` is flanked on BOTH sides by `sigmaIter k hk j [.B]`. -/
lemma sigmaIter_A_flanking (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (∀ i j, (sigmaIter k hk t [.A])[i]? = some (.beta j) →
      let w := sigmaIter k hk j.val [.A]
      w.length ≤ i ∧
      ((sigmaIter k hk t [.A]).drop (i - w.length)).take w.length = w ∧
      ((sigmaIter k hk t [.A]).drop (i + 1)).take w.length = w) ∧
    (∀ i j, (sigmaIter k hk t [.A])[i]? = some (.alpha j) →
      let w := sigmaIter k hk j.val [.B]
      w.length ≤ i ∧
      ((sigmaIter k hk t [.A]).drop (i - w.length)).take w.length = w ∧
      ((sigmaIter k hk t [.A]).drop (i + 1)).take w.length = w) := by
  induction t with
  | zero =>
    exact ⟨fun i j h => by cases i <;> simp [sigmaIter] at h,
           fun i j h => by cases i <;> simp [sigmaIter] at h⟩
  | succ m ih =>
    set z := sigmaIter k hk m [.A]
    have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (sigma k hk (z[p]'hp)).length),
        (sigmaList k hk z)[symPos k hk z p + d]? = some ((sigma k hk (z[p]'hp))[d]'hd) :=
      fun p hp d hd => flatMap_getElem?_at (sigma k hk) z hp hd
    have hlift_slice : ∀ (a : ℕ) (u : List (Sym k)),
        (z.drop a).take u.length = u →
        ((sigmaList k hk z).drop (symPos k hk z a)).take (sigmaList k hk u).length = sigmaList k hk u := by
      intro a u hu
      have hsp : sigmaList k hk z = sigmaList k hk (z.take a) ++ sigmaList k hk u ++
          sigmaList k hk (z.drop (a + u.length)) := by
        have h1 : z = z.take a ++ u ++ z.drop (a + u.length) := by
          calc z = z.take (a + u.length) ++ z.drop (a + u.length) := (List.take_append_drop _ _).symm
            _ = z.take a ++ (z.drop a).take u.length ++ z.drop (a + u.length) := by rw [List.take_add]
            _ = z.take a ++ u ++ z.drop (a + u.length) := by rw [hu]
        conv_lhs => rw [h1]
        rw [sigmaList_append, sigmaList_append]
      unfold symPos
      rw [hsp, List.append_assoc, List.drop_left, List.take_left]
    constructor
    · intro i j hi
      simp only [sigmaIter] at hi ⊢
      change (sigmaList k hk z)[i]? = some (.beta j) at hi
      have hi_lt : i < (sigmaList k hk z).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
      rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
      rw [hg] at hi; have heq := Option.some.inj hi
      cases hzp : z[p]'hp with
      | A =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        have hd1 : d = 1 := by
          rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq ⊢
        subst hd1
        have hj0 : j.val = 0 := by
          have := congrArg (fun s => match s with | Sym.beta a => a.val | _ => 0) heq
          simpa using this.symm
        simp only [hj0, sigmaIter, List.length_singleton]
        have hpos_le : symPos k hk z p + 3 ≤ (sigmaList k hk z).length := by
          have h1 := symPos_succ k hk hp; rw [hzp] at h1; simp [sigma] at h1
          have h2 : symPos k hk z (p + 1) ≤ (sigmaList k hk z).length := by
            rw [← symPos_last k hk z]
            by_cases he : p + 1 = z.length
            · rw [he]
            · exact (symPos_strictMono k hk z (by omega) (le_refl _)).le
          omega
        refine ⟨by omega, ?_, ?_⟩
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 - 1 = symPos k hk z p + 0 by omega]
            simpa [hzp, sigma] using hget_at p hp 0 (by rw [hzp]; simp [sigma])
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 + 1 = symPos k hk z p + 2 by omega]
            simpa [hzp, sigma] using hget_at p hp 2 (by rw [hzp]; simp [sigma])
      | B =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
      | alpha j' =>
        simp only [hzp, sigma] at hd heq; split_ifs at hd heq <;> simp at hd heq
      | beta j' =>
        simp only [hzp, sigma] at hd heq
        split_ifs at hd heq with hlt
        · have hd0 : d = 0 := by simp at hd; omega
          subst hd0
          have hj_eq : j.val = j'.val + 1 := by
            have := congrArg (fun s => match s with | Sym.beta a => a.val | _ => 0) heq
            simpa using this.symm
          rcases ih.1 p j' (by rw [List.getElem?_eq_getElem hp, hzp]) with ⟨hw_le, hleft, hright⟩
          set w' := sigmaIter k hk j'.val [.A]
          have hw_eq : sigmaIter k hk j.val [.A] = sigmaList k hk w' := by
            rw [hj_eq]; rfl
          rw [hw_eq, Nat.add_zero]
          have hpos_left : symPos k hk z (p - w'.length) + (sigmaList k hk w').length = symPos k hk z p := by
            have hsp : z.take p = z.take (p - w'.length) ++ w' := by
              calc z.take p = z.take (p - w'.length + w'.length) := by congr 1; omega
                _ = z.take (p - w'.length) ++ (z.drop (p - w'.length)).take w'.length := List.take_add
                _ = z.take (p - w'.length) ++ w' := by rw [hleft]
            unfold symPos
            rw [hsp, sigmaList_append, List.length_append]
          have hpos_right : symPos k hk z p + 1 = symPos k hk z (p + 1) := by
            rw [symPos_succ k hk hp, hzp]; simp [sigma, hlt]
          refine ⟨by omega, ?_, ?_⟩
          · rw [show symPos k hk z p - (sigmaList k hk w').length = symPos k hk z (p - w'.length) by omega]
            exact hlift_slice (p - w'.length) w' hleft
          · rw [hpos_right]
            exact hlift_slice (p + 1) w' hright
        · simp at hd heq
    · intro i j hi
      simp only [sigmaIter] at hi ⊢
      change (sigmaList k hk z)[i]? = some (.alpha j) at hi
      have hi_lt : i < (sigmaList k hk z).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
      rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
      rw [hg] at hi; have heq := Option.some.inj hi
      cases hzp : z[p]'hp with
      | B =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        have hd1 : d = 1 := by
          rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq ⊢
        subst hd1
        have hj0 : j.val = 0 := by
          have := congrArg (fun s => match s with | Sym.alpha a => a.val | _ => 0) heq
          simpa using this.symm
        simp only [hj0, sigmaIter, List.length_singleton]
        have hpos_le : symPos k hk z p + 3 ≤ (sigmaList k hk z).length := by
          have h1 := symPos_succ k hk hp; rw [hzp] at h1; simp [sigma] at h1
          have h2 : symPos k hk z (p + 1) ≤ (sigmaList k hk z).length := by
            rw [← symPos_last k hk z]
            by_cases he : p + 1 = z.length
            · rw [he]
            · exact (symPos_strictMono k hk z (by omega) (le_refl _)).le
          omega
        refine ⟨by omega, ?_, ?_⟩
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 - 1 = symPos k hk z p + 0 by omega]
            simpa [hzp, sigma] using hget_at p hp 0 (by rw [hzp]; simp [sigma])
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 + 1 = symPos k hk z p + 2 by omega]
            simpa [hzp, sigma] using hget_at p hp 2 (by rw [hzp]; simp [sigma])
      | A =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
      | beta j' =>
        simp only [hzp, sigma] at hd heq; split_ifs at hd heq <;> simp at hd heq
      | alpha j' =>
        simp only [hzp, sigma] at hd heq
        split_ifs at hd heq with hlt
        · have hd0 : d = 0 := by simp at hd; omega
          subst hd0
          have hj_eq : j.val = j'.val + 1 := by
            have := congrArg (fun s => match s with | Sym.alpha a => a.val | _ => 0) heq
            simpa using this.symm
          rcases ih.2 p j' (by rw [List.getElem?_eq_getElem hp, hzp]) with ⟨hw_le, hleft, hright⟩
          set w' := sigmaIter k hk j'.val [.B]
          have hw_eq : sigmaIter k hk j.val [.B] = sigmaList k hk w' := by
            rw [hj_eq]; rfl
          rw [hw_eq, Nat.add_zero]
          have hpos_left : symPos k hk z (p - w'.length) + (sigmaList k hk w').length = symPos k hk z p := by
            have hsp : z.take p = z.take (p - w'.length) ++ w' := by
              calc z.take p = z.take (p - w'.length + w'.length) := by congr 1; omega
                _ = z.take (p - w'.length) ++ (z.drop (p - w'.length)).take w'.length := List.take_add
                _ = z.take (p - w'.length) ++ w' := by rw [hleft]
            unfold symPos
            rw [hsp, sigmaList_append, List.length_append]
          have hpos_right : symPos k hk z p + 1 = symPos k hk z (p + 1) := by
            rw [symPos_succ k hk hp, hzp]; simp [sigma, hlt]
          refine ⟨by omega, ?_, ?_⟩
          · rw [show symPos k hk z p - (sigmaList k hk w').length = symPos k hk z (p - w'.length) by omega]
            exact hlift_slice (p - w'.length) w' hleft
          · rw [hpos_right]
            exact hlift_slice (p + 1) w' hright
        · simp at hd heq

/-- **Wing-Mismatch Strong Induction:** For any `n`, `a ≥ n + 1`, `b ≥ n`, the strings
    `[0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r)` and `[0, 0] ++ M r a`
    disagree at some index `d < 2 * Lval r n` (in fact `d < Lval r n + Lval r (n - k) + ...`). -/
theorem wing_mismatch_exists {r : ℕ} (hr : 2 ≤ r) :
    ∀ n a b, n + 1 ≤ a → n ≤ b →
      ∃ d < 2 * Lval r n,
        ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[d]? ≠ ([0, 0] ++ M r a)[d]? := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb
    set k := 2 * r + 1
    by_cases h1 : n < 2 * r - 1
    · -- M r n = P r n, M r (n + 1) = P r (n + 1) has a nonzero letter in {1..r} at index |M r n|
      -- whereas [0, 0] ++ M r n ++ [0, 0] ++ ... has 0 at index 2 + |M r n|!
      refine ⟨Lval r n, by unfold Lval; omega, ?_⟩
      have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
      have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n, Nat.sub_self]; rfl
      rcases M_prefix_le hr ha with ⟨t, ht⟩
      have hlt : (M r n).length < (M r (n + 1)).length := by
        rw [M_lt_k (by omega), M_lt_k (by omega)]; exact Pext_length_lt_succ hr (by omega)
      have hmem : (M r (n + 1))[(M r n).length]'hlt ∈ P r (n + 1) := by
        have hmeq : M r (n + 1) = P r (n + 1) := by rw [M_lt_k (by omega), Pext_lt (by omega)]
        exact hmeq ▸ List.getElem_mem hlt
      have hne0 : (M r (n + 1))[(M r n).length]'hlt ≠ 0 := by
        have := P_mem_bounds hr (by omega) hmem; omega
      have hr' : ([0, 0] ++ M r a)[Lval r n]? = some ((M r (n + 1))[(M r n).length]'hlt) := by
        rw [← ht, List.getElem?_append_right (by simp [Lval]),
            show Lval r n - ([0, 0] : List ℕ).length = (M r n).length by unfold Lval; simp,
            List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rw [hl, hr']
      intro heq; exact hne0 (Option.some.inj heq).symm
    · by_cases h2 : n = 2 * r - 1
      · refine ⟨Lval r n + 1, by unfold Lval; have := M_length_pos hr n; omega, ?_⟩
        have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
        have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + 1]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
              show Lval r n + 1 - Lval r n = 1 by omega]; rfl
        rcases M_prefix_le hr ha with ⟨t, ht⟩
        have hM_n : M r n = R r := by
          rw [h2, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
        have hM_n1 : M r (n + 1) = R r ++ [0] ++ R r := by
          rw [show n + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
        have hr' : ([0, 0] ++ M r a)[Lval r n + 1]? = some 1 := by
          rw [← ht, List.getElem?_append_right (by simp [Lval]),
              show Lval r n + 1 - ([0, 0] : List ℕ).length = (R r).length + 1 by unfold Lval; rw [hM_n]; simp,
              List.getElem?_append_left (by rw [hM_n1]; simp; have := R_length_ge_sixteen hr; omega),
              hM_n1, List.getElem?_append_right (by simp)]
          have hsub : (R r).length + 1 - (R r ++ [0]).length = 0 := by simp
          rw [hsub, List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
        rw [hl, hr']; simp
      · by_cases h3 : n = 2 * r
        · refine ⟨Lval r n + 2, by unfold Lval; have := M_length_pos hr n; omega, ?_⟩
          have hlen_n : ([0, 0] ++ M r n ++ [0, 0]).length = Lval r n + 2 := by
            unfold Lval; simp
          have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + 2]? = some (r + 1) := by
            rw [List.getElem?_append_right (by omega), hlen_n, Nat.sub_self,
                List.getElem?_map, List.getElem?_eq_getElem (M_length_pos hr b), M_getElem_zero hr b]
            simp [tau]; split_ifs <;> omega
          rcases M_prefix_le hr ha with ⟨t, ht⟩
          have hM_n : M r n = Ptop r := by
            rw [h3, M_lt_k (by omega), Pext_top]
          have hM_n1 : M r (n + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
            rw [show n + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
          have hr' : ([0, 0] ++ M r a)[Lval r n + 2]? = some 1 := by
            rw [← ht, List.getElem?_append_right (by simp [Lval]),
                show Lval r n + 2 - ([0, 0] : List ℕ).length = (Ptop r).length + 2 by unfold Lval; rw [hM_n]; simp,
                List.getElem?_append_left (by rw [hM_n1]; simp; have := Pext_length_pos (j := 2 * r) hr; rw [Pext_top] at this; omega),
                hM_n1, List.getElem?_append_right (by simp)]
            have hsub : (Ptop r).length + 2 - (Ptop r ++ [0, 0]).length = 0 := by simp
            rw [hsub]
            have h0 : (Ptop r)[0]? = some 1 := by
              rw [← Pext_top, List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]
            exact h0
          rw [hl, hr']
          intro heq; have := Option.some.inj heq; omega
        · have hnk : 2 * r + 1 ≤ n := by omega
          rcases M_prefix_le hr ha with ⟨t, ht⟩
          have hM_n1 := M_succ_ge_k (r := r) (n := n) hnk
          have hih := ih (n - (2 * r + 1)) (by omega) b n (by omega) (by omega)
          rcases hih with ⟨d', hd', hne'⟩
          have hL_ge : 2 * Lval r (n - (2 * r + 1)) ≤ Lval r n := by
            have := Lval_shift_k_ge_16 hr (n - (2 * r + 1))
            rw [show n - (2 * r + 1) + (2 * r + 1) = n by omega] at this
            omega
          refine ⟨Lval r n + d', by omega, ?_⟩
          have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
          have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + d']? =
              (([0, 0] ++ M r b)[d']?).map (tau r) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
                Nat.add_sub_cancel_left]
            have hmap : [0, 0] ++ (M r b).map (tau r) = ([0, 0] ++ M r b).map (tau r) := by
              simp [tau_zero]
            rw [hmap, List.getElem?_map]
          have hr_eq : ([0, 0] ++ M r a)[Lval r n + d']? =
              (([0, 0] ++ M r (n - (2 * r + 1)) ++ [0, 0] ++ (M r n).map (tau r))[d']?).map (tau r) := by
            have hprefix : ([0, 0] ++ M r n) ++ ([0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n) ++ t =
                [0, 0] ++ M r a := by
              rw [← ht, hM_n1]; simp [List.append_assoc]
            have hlen_tail : d' < ([0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n).length := by
              have hle' : 2 * Lval r (n - (2 * r + 1)) ≤ (M r n).length := by
                have := Lval_shift_k_ge_16 hr (n - (2 * r + 1))
                rw [show n - (2 * r + 1) + (2 * r + 1) = n by omega] at this
                have hpos := M_length_pos hr (n - (2 * r + 1))
                unfold Lval at this ⊢; omega
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
              omega
            rw [← hprefix, List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
                Nat.add_sub_cancel_left, List.getElem?_append_left hlen_tail]
            have hmap : [0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n =
                ([0, 0] ++ M r (n - (2 * r + 1)) ++ [0, 0] ++ (M r n).map (tau r)).map (tau r) := by
              simp [tau_zero, List.map_map, Function.comp_def, tau_invol, List.append_assoc]
            rw [hmap, List.getElem?_map]
          rw [hl, hr_eq]
          intro heq
          apply hne'
          have hinj : Function.Injective (Option.map (tau r)) := Option.map_injective (tau_injective r)
          exact (hinj heq).symm

/-!
## Section 6: Lemma 3 — Infinite Richness of `w_odd r`

We prove `IsRich (F r n)` for every `n : ℕ` using Droubay–Justin–Pirillo's
palindromic closure theorem (`IsRich.palClosure`), avoiding any fragile return-word
casework, and deduce `IsInfRich (w_odd r)` for all `r ≥ 2`.
-/

/-- Structural decomposition of `sigmaIter k hk t [.A]` for `t ≤ k` and `t = k + 1`. -/
lemma singleton_infix_iff {α : Type*} {a : α} {l : List α} : [a] <:+: l ↔ a ∈ l :=
  ⟨fun h => h.subset (by simp),
   fun h => by rcases List.append_of_mem h with ⟨s, t, rfl⟩; exact ⟨s, t, by simp⟩⟩

lemma P_prefix_le {r i j : ℕ} (hr : 2 ≤ r) (hij : i ≤ j) (hj : j < 2 * r) :
    P r i <+: P r j := by
  have h := M_prefix_le hr hij
  rwa [M_lt_k (by omega), Pext_lt (by omega), M_lt_k (by omega), Pext_lt hj] at h

lemma sigmaIter_A_decomp_le_k (k : ℕ) (hk : 1 ≤ k) :
    ∀ t (ht : t < k),
      sigmaIter k hk (t + 1) [.A] =
        sigmaIter k hk t [.A] ++ [.beta ⟨t, ht⟩] ++ sigmaIter k hk t [.A] := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hmk : m < k := by omega
    have h1 := ih hmk
    calc sigmaIter k hk (m + 2) [.A]
        = sigmaList k hk (sigmaIter k hk (m + 1) [.A]) := rfl
      _ = sigmaList k hk (sigmaIter k hk m [.A] ++ [.beta ⟨m, hmk⟩] ++ sigmaIter k hk m [.A]) := by rw [h1]
      _ = sigmaIter k hk (m + 1) [.A] ++ sigma k hk (.beta ⟨m, hmk⟩) ++ sigmaIter k hk (m + 1) [.A] := by
          simp only [sigmaList_append]; simp [sigmaIter, sigmaList]
      _ = sigmaIter k hk (m + 1) [.A] ++ [.beta ⟨m + 1, hm⟩] ++ sigmaIter k hk (m + 1) [.A] := by
          simp [sigma, hm]

lemma sigmaIter_A_decomp_k_succ (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk (k + 1) [.A] =
      sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A] := by
  have hk1 : k - 1 < k := by omega
  have h1 := sigmaIter_A_decomp_le_k k hk (k - 1) hk1
  rw [show k - 1 + 1 = k by omega] at h1
  have hstep : sigmaList k hk (sigmaIter k hk (k - 1) [.A]) = sigmaIter k hk k [.A] := by
    change sigmaIter k hk (k - 1 + 1) [.A] = sigmaIter k hk k [.A]
    rw [show k - 1 + 1 = k by omega]
  calc sigmaIter k hk (k + 1) [.A]
      = sigmaList k hk (sigmaIter k hk k [.A]) := rfl
    _ = sigmaList k hk (sigmaIter k hk (k - 1) [.A] ++ [.beta ⟨k - 1, hk1⟩] ++ sigmaIter k hk (k - 1) [.A]) := by
        rw [h1]
    _ = sigmaIter k hk k [.A] ++ sigma k hk (.beta ⟨k - 1, hk1⟩) ++ sigmaIter k hk k [.A] := by
        simp only [sigmaList_append, hstep]; simp [sigmaList]
    _ = sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A] := by
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp [sigma, hnot]

lemma sigmaIter_B_eq_map_flip (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    sigmaIter k hk t [.B] = (sigmaIter k hk t [.A]).map flipSym := by
  have hB : ([.B] : List (Sym k)) = ([.A] : List (Sym k)).map flipSym := rfl
  rw [hB, sigmaIter_map_flip]

lemma sigmaIter_A_decomp_2k1 (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk (2 * k + 1) [.A] =
      sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
  calc sigmaIter k hk (2 * k + 1) [.A]
      = sigmaIter k hk k (sigmaIter k hk (k + 1) [.A]) := by
        rw [← sigmaIter_add]; congr 1; omega
    _ = sigmaIter k hk k (sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A]) := by
        rw [sigmaIter_A_decomp_k_succ k hk]
    _ = sigmaIter k hk (2 * k) [.A] ++ sigmaIter k hk k [.B] ++ sigmaIter k hk (2 * k) [.A] := by
        simp only [sigmaIter_append, ← sigmaIter_add, show k + k = 2 * k by omega]
    _ = sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
        rw [sigmaIter_B_eq_map_flip]

/-- In `sigmaIter k hk (2*k + 2) [.A]`, every `.A` EXCEPT the unique center index
    `idx_mid = (sigmaIter k hk (2*k + 1) [.A]).length + (sigmaIter k hk k [.A]).length`
    is part of `[.A, .beta 0, .A]`. -/
lemma sigmaIter_A_2k2_every_A_except_mid (k : ℕ) (hk : 1 ≤ k) {i : ℕ}
    (hi : (sigmaIter k hk (2 * k + 2) [.A])[i]? = some .A)
    (hne : i ≠ (sigmaIter k hk (2 * k + 1) [.A]).length + (sigmaIter k hk k [.A]).length) :
    ((sigmaIter k hk (2 * k + 2) [.A])[i + 1]? = some (.beta ⟨0, hk⟩) ∧
     (sigmaIter k hk (2 * k + 2) [.A])[i + 2]? = some .A) ∨
    (2 ≤ i ∧ (sigmaIter k hk (2 * k + 2) [.A])[i - 2]? = some .A ∧
     (sigmaIter k hk (2 * k + 2) [.A])[i - 1]? = some (.beta ⟨0, hk⟩)) := by
  set z := sigmaIter k hk (2 * k + 1) [.A]
  have hz_eq : sigmaIter k hk (2 * k + 2) [.A] = sigmaList k hk z := rfl
  rw [hz_eq] at hi ⊢
  have hi_lt : i < (sigmaList k hk z).length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
  rw [hg] at hi
  have heq := Option.some.inj hi
  have hget_at : ∀ d' (hd' : d' < (sigma k hk (z[p]'hp)).length),
      (sigmaList k hk z)[symPos k hk z p + d']? = some ((sigma k hk (z[p]'hp))[d']'hd') :=
    fun d' hd' => flatMap_getElem?_at (sigma k hk) z hp hd'
  cases hzp : z[p]'hp with
  | A =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · left
      refine ⟨?_, ?_⟩
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 2 (by rw [hzp]; simp [sigma])
    · simp at heq
    · right
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z p + 2 - 2 = symPos k hk z p + 0 by omega]
        simpa [hzp, sigma] using hget_at 0 (by rw [hzp]; simp [sigma])
      · rw [show symPos k hk z p + 2 - 1 = symPos k hk z p + 1 by omega]
        simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
  | B =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
  | beta j =>
    simp only [hzp, sigma] at hd heq
    by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd heq
  | alpha j =>
    exfalso
    simp only [hzp, sigma] at hd heq
    by_cases hlt : j.val + 1 < k
    · simp [hlt] at hd heq
    · simp only [hlt, ↓reduceDIte, List.length_singleton] at hd heq
      have hd0 : d = 0 := by omega
      subst hd0
      have hk1 : k - 1 < k := by omega
      have hj_eq : j = ⟨k - 1, hk1⟩ := Fin.ext (by have := j.isLt; simp; omega)
      subst hj_eq
      -- Show p MUST be (Z (2k)).length + (Z (k - 1)).length!
      have hdecomp : z = sigmaIter k hk (2 * k) [.A] ++
          (sigmaIter k hk (k - 1) [.A]).map flipSym ++
          [.alpha ⟨k - 1, by omega⟩] ++
          (sigmaIter k hk (k - 1) [.A]).map flipSym ++
          sigmaIter k hk (2 * k) [.A] := by
        have h1 := sigmaIter_A_decomp_2k1 k hk
        have h2 := sigmaIter_A_decomp_le_k k hk (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h2
        calc z = sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] := h1
          _ = sigmaIter k hk (2 * k) [.A] ++
                (sigmaIter k hk (k - 1) [.A] ++ [Sym.beta ⟨k - 1, hk1⟩] ++ sigmaIter k hk (k - 1) [.A]).map flipSym ++
                sigmaIter k hk (2 * k) [.A] := by rw [h2]
          _ = _ := by simp [flipSym, List.append_assoc]
      have hno1 : Sym.alpha ⟨k - 1, hk1⟩ ∉ sigmaIter k hk (2 * k) [.A] := by
        intro hmem; have := (sigmaIter_A_mem_bounds k hk (2 * k)).2.2 ⟨k - 1, hk1⟩ hmem; omega
      have hno2 : Sym.alpha ⟨k - 1, hk1⟩ ∉ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨x, hx, hxf⟩
        have hxb : x = Sym.beta ⟨k - 1, hk1⟩ := by
          have := congrArg flipSym hxf
          rw [flipSym_invol] at this; exact this
        subst hxb
        have := (sigmaIter_A_mem_bounds k hk (k - 1)).1 ⟨k - 1, hk1⟩ hx; omega
      set L1 := (sigmaIter k hk (2 * k) [.A]).length
      set L2 := (sigmaIter k hk (k - 1) [.A]).length
      have hp_eq : p = L1 + L2 := by
        have hget : z[p]? = some (.alpha ⟨k - 1, hk1⟩) := by
          rw [List.getElem?_eq_getElem hp, hzp]
        by_contra hp_ne
        rcases lt_or_gt_of_ne hp_ne with hltp | hgtp
        · have hmem : Sym.alpha ⟨k - 1, hk1⟩ ∈
              sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
            have h1 : (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym)[p]? =
                some (.alpha ⟨k - 1, hk1⟩) := by
              rw [hdecomp] at hget
              have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] =
                  (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym) ++
                  ([.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A]) := by simp [List.append_assoc]
              rw [hrew, List.getElem?_append_left (by simp [L1, L2]; omega)] at hget
              exact hget
            exact List.mem_of_getElem? h1
          rw [List.mem_append] at hmem
          rcases hmem with hm | hm
          · exact hno1 hm
          · exact hno2 hm
        · have hmem : Sym.alpha ⟨k - 1, hk1⟩ ∈
              (sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
            have h1 : ((sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A])[p - (L1 + L2 + 1)]? =
                some (.alpha ⟨k - 1, hk1⟩) := by
              rw [hdecomp] at hget
              have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] =
                  (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩]) ++
                  ((sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A]) := by
                simp [List.append_assoc]
              rw [hrew, List.getElem?_append_right (by simp [L1, L2]; omega)] at hget
              have hlen_pre : (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [Sym.alpha ⟨k - 1, hk1⟩]).length = L1 + L2 + 1 := by simp [L1, L2]; omega
              rwa [hlen_pre] at hget
            exact List.mem_of_getElem? h1
          rw [List.mem_append] at hmem
          rcases hmem with hm | hm
          · exact hno2 hm
          · exact hno1 hm
      apply hne
      rw [Nat.add_zero, hp_eq]
      unfold symPos
      have htake_eq : z.take (L1 + L2) =
          sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
        rw [hdecomp]
        have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            sigmaIter k hk (2 * k) [.A] =
            (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym) ++
            ([.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            sigmaIter k hk (2 * k) [.A]) := by simp [List.append_assoc]
        rw [hrew, show L1 + L2 = (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym).length by
            simp [L1, L2], List.take_left]
      rw [htake_eq, sigmaList_append, List.length_append, sigmaList_map_flip, List.length_map]
      have hlen1 : (sigmaList k hk (sigmaIter k hk (2 * k) [.A])).length =
          (sigmaIter k hk (2 * k + 1) [.A]).length := rfl
      have hlen2 : (sigmaList k hk (sigmaIter k hk (k - 1) [.A])).length =
          (sigmaIter k hk k [.A]).length := by
        show (sigmaIter k hk (k - 1 + 1) [.A]).length = (sigmaIter k hk k [.A]).length
        rw [show k - 1 + 1 = k by omega]
      rw [hlen1, hlen2]

/-- Helper: `ValidZ` is preserved under `sigmaIter`. -/
lemma validZ_sigmaIter {k : ℕ} {hk : 1 ≤ k} (t : ℕ) {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (sigmaIter k hk t z) := by
  induction t with
  | zero => exact hz
  | succ m ih => exact validZ_sigmaList ih

lemma validZ_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A] :=
  { nonempty := by simp
    first_AB := Or.inl rfl
    last_AB := Or.inl rfl
    no_AA := fun i ⟨h1, h2⟩ => by cases i <;> simp at h1 h2
    no_BB := fun i ⟨h1, h2⟩ => by cases i <;> simp at h1 h2
    beta_flank := fun i j h => by cases i <;> simp at h
    alpha_flank := fun i j h => by cases i <;> simp at h }

lemma validZ_A_beta0_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A, .beta ⟨0, hk⟩, .A] := by
  have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaList k hk [.A] := by simp [sigmaList, sigma]
  rw [this]; exact validZ_sigmaList (validZ_A k hk)

/-- For every `n ≥ 2 * r + 2`, `F r (n - 1)` occurs in `F r n` ONLY at index `0` or at the end
    (never strictly in the interior of `F r n`). -/
lemma F_pred_no_interior_occ {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * r + 2 ≤ n)
    {pre suf : List ℕ} (h : pre ++ F r (n - 1) ++ suf = F r n) :
    pre = [] ∨ suf = [] := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  set d := n - 1 - k
  have hFn1 : F r (n - 1) = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r d, show k + d = n - 1 by omega]
  have hFn : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])) ++ [0, 0] := by
    have h1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
      have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
        simp [sigmaIter, sigmaList, sigma]
      rw [this, ← sigmaIter_add]
    rw [h1, ← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (d + 1), show k + (d + 1) = n by omega]
  rw [hFn1, hFn] at h
  rcases infix_renderBlocks_parse hr h with ⟨t_b, _, hpos_b, htake_b⟩
  have hsp_b : (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b ++
      expandWord k hk (sigmaIter k hk d [.A]) ++
      (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).drop
        (t_b + (expandWord k hk (sigmaIter k hk d [.A])).length) =
      expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) := by
    calc _ = (expandWord k hk _).take t_b ++ ((expandWord k hk _).drop t_b).take _ ++ _ := by rw [htake_b]
      _ = (expandWord k hk _).take (t_b + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  have hz1 : ValidZ k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) :=
    validZ_sigmaIter d (validZ_A_beta0_A k hk)
  have hu1 : ValidZ k hk (sigmaIter k hk d [.A]) :=
    validZ_sigmaIter d (validZ_A k hk)
  rcases expandWord_infix_parse hz1 hu1 hsp_b with ⟨t_s, _, hpos_s, htake_s⟩
  have hsp_s : (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s ++
      sigmaIter k hk d [.A] ++
      (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).drop (t_s + (sigmaIter k hk d [.A]).length) =
      sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] := by
    calc _ = (sigmaIter k hk d _).take t_s ++ ((sigmaIter k hk d _).drop t_s).take _ ++ _ := by rw [htake_s]
      _ = (sigmaIter k hk d _).take (t_s + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  rcases sigmaIter_infix_parse d (validZ_A_beta0_A k hk) (validZ_A k hk) hsp_s with
    ⟨idx, hidx_le, hpos_idx, htake_idx⟩
  simp only [List.length_cons, List.length_nil] at hidx_le htake_idx
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with rfl | rfl | rfl | rfl
  · left
    have ht_s0 : t_s = 0 := by
      have hnil : sigmaIter k hk d ([] : List (Sym k)) = [] := by
        induction d with | zero => rfl | succ m ihm => simp [sigmaIter, sigmaList, ihm]
      have hlen_take : ((sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s).length = 0 := by
        simpa [hnil] using hpos_idx
      have hts_le : t_s ≤ (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).length := by
        by_contra hgt; rw [List.take_of_length_le (by omega)] at hlen_take
        exact hz1.nonempty (List.eq_nil_of_length_eq_zero hlen_take)
      rw [List.length_take_of_le hts_le] at hlen_take; exact hlen_take
    have ht_b0 : t_b = 0 := by
      have hlen_take : ((expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b).length = 0 := by
        simpa [ht_s0, expandWord] using hpos_s
      rw [List.length_take_of_le (by omega)] at hlen_take; exact hlen_take
    rw [ht_b0, blockPos_zero] at hpos_b
    exact List.eq_nil_of_length_eq_zero hpos_b
  · simp at htake_idx
  · right
    have htake2 : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)).take 2 = [.A, .beta ⟨0, hk⟩] := rfl
    rw [htake2] at hpos_idx
    have ht_s_eq : t_s = (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]).length := by
      have hts_le : t_s ≤ (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).length := by
        have hlen := congrArg List.length hsp_s
        simp only [List.length_append] at hlen
        by_contra hgt
        rw [List.take_of_length_le (by omega)] at hsp_s
        have hlen2 := congrArg List.length hsp_s
        simp only [List.length_append] at hlen2
        have hpos_u : 0 < (sigmaIter k hk d [.A]).length := List.length_pos_iff_ne_nil.mpr hu1.nonempty
        omega
      rw [List.length_take_of_le hts_le] at hpos_idx; exact hpos_idx
    have htake_s_eq : (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s =
        sigmaIter k hk d [.A, .beta ⟨0, hk⟩] := by
      have hsp3 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] =
          sigmaIter k hk d [.A, .beta ⟨0, hk⟩] ++ sigmaIter k hk d [.A] := by
        rw [← sigmaIter_append]; rfl
      rw [hsp3, ht_s_eq, List.take_left]
    rw [htake_s_eq] at hpos_s
    have ht_b_eq : t_b = (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])).length := by
      rw [List.length_take_of_le (by omega)] at hpos_s; exact hpos_s
    have htake_b_eq : (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b =
        expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]) := by
      have hsp3 : expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) =
          expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]) ++
          expandWord k hk (sigmaIter k hk d [.A]) := by
        rw [← expandWord_append, ← sigmaIter_append]; rfl
      rw [hsp3, ht_b_eq, List.take_left]
    have hpre_len : pre.length = (renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]))).length := by
      rw [hpos_b]; unfold blockPos; rw [htake_b_eq]
    have htot := congrArg List.length h
    have hsp3 : renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])) =
        renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])) ++
        renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) := by
      rw [← renderBlocks_append, ← expandWord_append, ← sigmaIter_append]; rfl
    rw [hsp3] at htot
    simp only [List.length_append] at htot
    exact List.eq_nil_of_length_eq_zero (by omega)
  · simp at htake_idx

/-- Any nonempty `0`-free factor of `renderBlocks r bs ++ [0, 0]` lies inside `blockWord r b`
    for some `b ∈ bs`. -/
lemma zero_free_infix_renderBlocks {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))}
    {u : List ℕ} (hu_ne : u ≠ []) (hno0 : 0 ∉ u) (hinf : u <:+: renderBlocks r bs ++ [0, 0]) :
    ∃ b ∈ bs, u <:+: blockWord r b := by
  have hno00 : ¬ ([0, 0] <:+: u) := by
    intro h00; exact hno0 (h00.subset (by simp))
  rcases factor_no_zero_zero_in_block hr hinf hno00 with hle1 | ⟨b, hb, hsub⟩
  · -- u = [c] with c ≠ 0: check membership in renderBlocks r bs ++ [0, 0]
    have hu_len : u.length = 1 := by
      have : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne; omega
    obtain ⟨c, rfl⟩ : ∃ c, u = [c] := by
      cases u with
      | nil => exact absurd rfl hu_ne
      | cons a l =>
        simp at hu_len; subst hu_len; exact ⟨a, rfl⟩
    have hc_ne0 : c ≠ 0 := fun h => hno0 (by simp [h])
    have hc_mem : c ∈ renderBlocks r bs ++ [0, 0] := hinf.subset (by simp)
    rw [List.mem_append] at hc_mem
    rcases hc_mem with hm | hm
    · have hmem_bs : ∀ l : List (ElemBlock (2 * r + 1)), c ∈ renderBlocks r l → ∃ b ∈ l, [c] <:+: blockWord r b := by
        intro l
        induction l with
        | nil => intro hm'; simp [renderBlocks] at hm'
        | cons b bs ih =>
          intro hm'
          rw [renderBlocks_cons] at hm'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with ((rfl | rfl) | hmb) | hmbs
          · exact absurd rfl hc_ne0
          · exact absurd rfl hc_ne0
          · exact ⟨b, List.mem_cons_self, singleton_infix_iff.mpr hmb⟩
          · rcases ih hmbs with ⟨b', hb', hsub'⟩
            exact ⟨b', List.mem_cons_of_mem b hb', hsub'⟩
      exact hmem_bs bs hm
    · simp at hm; exact absurd hm hc_ne0
  · refine ⟨b, hb, ?_⟩
    rcases hsub with ⟨s, t, hst⟩
    have hs_pos : 1 ≤ s.length := by
      by_contra h0
      have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs_nil
      have h0_mem : 0 ∈ u := by
        have hget := congrArg (fun l => l[0]?) hst
        have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne
        simp only [List.nil_append, List.append_assoc, List.getElem?_append_left hu_pos,
            List.cons_append, List.getElem?_cons_zero] at hget
        exact List.mem_of_getElem? hget
      exact hno0 h0_mem
    have ht_pos : 1 ≤ t.length := by
      by_contra h0
      have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht_nil
      have h0_mem : 0 ∈ u := by
        have hget := congrArg (fun l => l[l.length - 1]?) hst
        have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne
        simp only [List.append_nil] at hget
        have hlast_r : ([0] ++ blockWord r b ++ [0])[([0] ++ blockWord r b ++ [0]).length - 1]? = some 0 := by
          rw [List.getElem?_append_right (by simp)]
          have : ([0] ++ blockWord r b ++ [0]).length - 1 - ([0] ++ blockWord r b).length = 0 := by simp
          rw [this]; rfl
        have hlast_l : (s ++ u)[(s ++ u).length - 1]? = u[u.length - 1]? := by
          rw [List.getElem?_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [hlast_l, hlast_r] at hget
        exact List.mem_of_getElem? hget
      exact hno0 h0_mem
    refine ⟨s.drop 1, t.dropLast, ?_⟩
    have h1 := congrArg (fun l => (l.drop 1).dropLast) hst
    have hdrop1 : (s ++ u ++ t).drop 1 = s.drop 1 ++ u ++ t := by
      rw [List.append_assoc, List.drop_append_of_le_length hs_pos, List.append_assoc]
    have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdl : (s.drop 1 ++ u ++ t).dropLast = s.drop 1 ++ u ++ t.dropLast :=
      List.dropLast_append_of_ne_nil ht_ne
    have hrhs : (([0] ++ blockWord r b ++ [0]).drop 1).dropLast = blockWord r b := by
      simp [List.dropLast_concat]
    rw [hdrop1, hdl, hrhs] at h1
    exact h1

/-- Base richness: `IsRich (F r n)` for all `n ≤ 2 * r + 1`. -/
lemma F_isRich_base {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ 2 * r + 1) : IsRich (F r n) := by
  have hP_rich : ∀ j (hj : j < 2 * r), IsRich (P r j) := by
    intro j hj
    exact (B_R_isRich hr).2.of_infix (P_prefix_R hr hj).isInfix
  have h00_P_rich : ∀ j (hj : j < 2 * r), IsRich ([0, 0] ++ P r j ++ [0, 0]) := by
    intro j hj
    have hno0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr hj h; omega
    have hP_ne : P r j ≠ [] := List.ne_nil_of_length_pos (P_length_pos hr hj)
    have h1 : IsRich ([0] ++ P r j) := by
      rw [show [0] ++ P r j = (P r j ++ [0]).reverse by
        rw [List.reverse_append, P_isPal hr hj]; rfl]
      apply IsRich.reverse
      exact (hP_rich j hj).append_singleton [0] (by simp) rfl ⟨P r j, by simp⟩
        (fun hinf => hno0 (singleton_infix_iff.mp hinf))
    have h2 : IsRich ([0, 0] ++ P r j) := by
      rw [show [0, 0] ++ P r j = ((P r j ++ [0]) ++ [0]).reverse by
        rw [List.reverse_append, List.reverse_append, P_isPal hr hj]; rfl]
      apply IsRich.reverse
      have h1' : IsRich (P r j ++ [0]) := by
        have h := h1.reverse
        rw [List.reverse_append, P_isPal hr hj] at h
        exact h
      exact h1'.append_singleton [0, 0] (by simp) rfl ⟨P r j, by simp⟩ (by
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have h0in : 0 ∈ P r j := by
          have hs_lt : s.length < (P r j).length := by omega
          have hget := congrArg (fun l => l[s.length]?) hst
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.cons_append, List.getElem?_cons_zero] at hget
          rw [List.getElem?_append_left hs_lt] at hget
          exact List.mem_of_getElem? hget.symm
        exact hno0 h0in)
    -- Now append [0] (pal suffix [0] ++ P r j ++ [0]) and [0] (pal suffix [0, 0] ++ P r j ++ [0, 0])!
    have h3 : IsRich ([0, 0] ++ P r j ++ [0]) := by
      refine h2.append_singleton ([0] ++ P r j ++ [0]) (by simp)
        (by simpa [List.append_assoc] using isPal_append_reverse [0] (P r j) (P_isPal hr hj))
        ⟨[0], by simp [List.append_assoc]⟩ ?_
      rintro ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have h0in : 0 ∈ P r j := by
        have hP_pos := P_length_pos hr hj
        have hidx : s.length + 1 + (P r j).length ≥ 2 := by omega
        have hidx_lt : s.length + 1 + (P r j).length < ([0, 0] ++ P r j).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hget := congrArg (fun l => l[s.length + 1 + (P r j).length]?) hst
        have hl : (s ++ ([0] ++ P r j ++ [0]) ++ t)[s.length + 1 + (P r j).length]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
              show s.length + 1 + (P r j).length - s.length = 1 + (P r j).length by omega,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp)]
          have hsub : 1 + (P r j).length - ([0] ++ P r j).length = 0 := by simp; omega
          rw [hsub]; rfl
        rw [hl, List.getElem?_append_right (by simp; omega)] at hget
        exact List.mem_of_getElem? hget.symm
      exact hno0 h0in
    have h4 : IsRich (([0, 0] ++ P r j ++ [0]) ++ [0]) := by
      refine h3.append_singleton ([0, 0] ++ P r j ++ [0, 0]) (by simp)
        (by simpa [List.append_assoc] using isPal_append_reverse [0, 0] (P r j) (P_isPal hr hj))
        ⟨[], by simp [List.append_assoc]⟩ ?_
      rintro ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    simpa [List.append_assoc] using h4
  by_cases h1 : n < 2 * r
  · unfold F; rw [M_lt_k (by omega), Pext_lt h1]; exact h00_P_rich n h1
  · have hF_top_rich : IsRich (F r (2 * r)) := by
      -- F r (2r) = [0, 0] ++ R r ++ [0] ++ R r ++ [0, 0] = ([0, 0] ++ R r) ++ [0] ++ ([0, 0] ++ R r).reverse!
      have hno0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
      have hR_pal : IsPal (R r) := R_isPal hr
      have h2R : IsRich ([0, 0] ++ R r) := by
        have hfull := h00_P_rich (2 * r - 1) (by omega)
        rw [P_last hr] at hfull
        exact hfull.of_infix ⟨[], [0, 0], by simp⟩
      have h2R0 : IsRich ([0, 0] ++ R r ++ [0]) := by
        have hfull := h00_P_rich (2 * r - 1) (by omega)
        rw [P_last hr] at hfull
        exact hfull.of_infix ⟨[], [0], by simp [List.append_assoc]⟩
      -- Wait: can we apply IsRich.palClosure with p = [0, 0] ++ R r, s = [0]?
      -- NO! [0] occurs in [0, 0] ++ R r! Instead apply IsRich.palClosure to p = [0] ++ R r? Still no.
      -- Direct 1-letter extension from [0, 0] ++ R r ++ [0] across R r, then [0], [0]!
      have hmid : IsRich ([0, 0] ++ R r ++ [0] ++ R r) := by
        rw [isRich_iff_hasUniPalSuffix]
        have hbase := (isRich_iff_hasUniPalSuffix _).mp h2R0
        intro m hm1 hmle
        by_cases hle0 : m ≤ ([0, 0] ++ R r ++ [0]).length
        · rw [List.take_append_of_le_length hle0]
          exact hbase m hm1 hle0
        · set t := m - ([0, 0] ++ R r ++ [0]).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ (R r).length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hmle ⊢
            change m - ([0, 0] ++ R r ++ [0]).length ≤ (R r).length
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have htake : ([0, 0] ++ R r ++ [0] ++ R r).take m = [0, 0] ++ R r ++ [0] ++ (R r).take t := by
            rw [List.take_append, List.take_of_length_le (by omega)]
          rw [htake]
          let u := ((R r).take t).reverse ++ [0] ++ (R r).take t
          refine ⟨u, by simp [u], ?_, ?_, ?_⟩
          · simpa [u, List.append_assoc] using isPal_append_reverse ((R r).take t).reverse [0] rfl |> fun h => by
              simpa [List.reverse_reverse] using h
          · refine ⟨[0, 0] ++ (R r).take ((R r).length - t), ?_⟩
            have hrev : ((R r).take t).reverse = (R r).drop ((R r).length - t) := by
              have h1 : ((R r).take t).reverse = ((R r).reverse.take t).reverse := by rw [hR_pal]
              rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
            simp only [u, hrev, ← List.append_assoc]
            rw [List.append_assoc [0, 0], List.take_append_drop]
          · rintro ⟨a, b, hab⟩
            have hne_t : (R r).take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.dropLast_append_of_ne_nil hne_t] at hab
            have hlen_t : ((R r).take t).length = t := List.length_take_of_le htle
            have h0_at : ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast)[a.length + t]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - a.length = t by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, Nat.sub_self]; rfl
            have hprev_ne0 : ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast)[a.length + t - 1]? ≠ some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - 1 - a.length = t - 1 by omega,
                  List.getElem?_append_left (by simp [u, hlen_t]; omega)]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_left (by simp [hlen_t]; omega)]
              intro h0
              have hmem : 0 ∈ ((R r).take t).reverse := List.mem_of_getElem? h0
              rw [List.mem_reverse] at hmem
              exact hno0 (List.mem_of_mem_take hmem)
            have hidx_lt : a.length + t < ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast).length := by
              have := congrArg List.length hab; simp [u, hlen_t] at this ⊢; omega
            have hidx_eq : a.length + t = 2 + (R r).length := by
              by_contra hne_idx
              rcases lt_or_gt_of_ne hne_idx with hlt | hgt
              · rcases (show a.length + t = 1 ∨ 2 ≤ a.length + t by omega) with heq1 | hge2
                · rw [show a.length + t - 1 = 0 by omega] at hprev_ne0
                  exact hprev_ne0 rfl
                · rw [List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by simp; omega)] at h0_at
                  exact hno0 (List.mem_of_getElem? h0_at)
              · rw [List.getElem?_append_right (by simp; omega)] at h0_at
                exact hno0 (List.mem_of_mem_take (List.mem_of_mem_dropLast (List.mem_of_getElem? h0_at)))
            have hlen := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_cons,
                List.length_nil, List.length_dropLast] at hlen
            omega
      -- Now append [0] and [0] to [0, 0] ++ R r ++ [0] ++ R r!
      have hmid0 : IsRich ([0, 0] ++ R r ++ [0] ++ R r ++ [0]) := by
        refine hmid.append_singleton ([0] ++ R r ++ [0] ++ R r ++ [0]) (by simp)
          (by
            have hP := Ptop_isPal hr
            simpa [Ptop, List.append_assoc] using isPal_append_reverse [0] (Ptop r) hP)
          ⟨[0], by simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have h0_at : ([0, 0] ++ R r ++ [0] ++ R r)[s.length + 2 * (R r).length + 2]? = some 0 := by
          rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
              show s.length + 2 * (R r).length + 2 - s.length = 2 * (R r).length + 2 by omega,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega)]
          have : 2 * (R r).length + 2 - ([0] ++ R r ++ [0] ++ R r).length = 0 := by simp; omega
          rw [this]; rfl
        have hge : ([0, 0] ++ R r ++ [0]).length ≤ s.length + 2 * (R r).length + 2 := by
          simp; have := R_length_ge_sixteen hr; omega
        rw [List.getElem?_append_right hge] at h0_at
        exact hno0 (List.mem_of_getElem? h0_at)
      have hmid00 : IsRich (([0, 0] ++ R r ++ [0] ++ R r ++ [0]) ++ [0]) := by
        refine hmid0.append_singleton ([0, 0] ++ R r ++ [0] ++ R r ++ [0, 0]) (by simp)
          (by
            have hP := Ptop_isPal hr
            simpa [Ptop, List.append_assoc] using isPal_append_reverse [0, 0] (Ptop r) hP)
          ⟨[], by simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      simpa [F, M_lt_k (show 2 * r < 2 * r + 1 by omega), Pext_top, Ptop, List.append_assoc] using hmid00
    by_cases h2 : n = 2 * r
    · subst h2; exact hF_top_rich
    · have h3 : n = 2 * r + 1 := by omega
      subst h3
      -- F r (2r + 1) = F r (2r) ++ Ptop r ++ [0, 0]
      have hPtop_no00 : ¬ ([0, 0] <:+: Ptop r) := by
        have := Pext_no_zero_zero (j := 2 * r) hr; rwa [Pext_top] at this
      have hPtop_pal : IsPal (Ptop r) := Ptop_isPal hr
      have hPtop_first : (Ptop r)[0]'(by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this) = 1 := by
        have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
      have hmid : IsRich (F r (2 * r) ++ Ptop r) := by
        rw [isRich_iff_hasUniPalSuffix]
        have hbase := (isRich_iff_hasUniPalSuffix _).mp hF_top_rich
        intro m hm1 hmle
        by_cases hle0 : m ≤ (F r (2 * r)).length
        · rw [List.take_append_of_le_length hle0]
          exact hbase m hm1 hle0
        · set t := m - (F r (2 * r)).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ (Ptop r).length := by simp at hmle; omega
          rw [List.take_append, List.take_of_length_le (by omega)]
          let u := ((Ptop r).take t).reverse ++ [0, 0] ++ (Ptop r).take t
          refine ⟨u, by simp [u], ?_, ?_, ?_⟩
          · simpa [u, List.append_assoc] using isPal_append_reverse ((Ptop r).take t).reverse [0, 0] rfl |> fun h => by
              simpa [List.reverse_reverse] using h
          · refine ⟨[0, 0] ++ (Ptop r).take ((Ptop r).length - t), ?_⟩
            have hrev : ((Ptop r).take t).reverse = (Ptop r).drop ((Ptop r).length - t) := by
              have h1 : ((Ptop r).take t).reverse = ((Ptop r).reverse.take t).reverse := by rw [hPtop_pal]
              rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
            have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
              unfold F; rw [M_lt_k (by omega), Pext_top]
            have ht_eq : t = m - ([0, 0] ++ Ptop r ++ [0, 0]).length := by simp [t, hF_eq]
            rw [hF_eq, ← ht_eq]
            simp only [u, hrev, ← List.append_assoc]
            rw [List.append_assoc [0, 0], List.take_append_drop]
          · rintro ⟨a, b, hab⟩
            have hne_t : (Ptop r).take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.dropLast_append_of_ne_nil hne_t] at hab
            have hlen_t : ((Ptop r).take t).length = t := List.length_take_of_le htle
            have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
              unfold F; rw [M_lt_k (by omega), Pext_top]
            rw [hF_eq] at hab
            have h00_0 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[a.length + t]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - a.length = t by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, Nat.sub_self]; rfl
            have h00_1 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[a.length + t + 1]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t + 1 - a.length = t + 1 by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, show t + 1 - t = 1 by omega]; rfl
            have hidx_pos : 1 ≤ a.length + t := by omega
            have hidx_lt : a.length + t + 1 < ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast).length := by
              have := congrArg List.length hab; simp [u, hlen_t] at this ⊢; omega
            have hidx_eq : a.length + t = 2 + (Ptop r).length := by
              by_contra hne_idx
              rcases lt_or_gt_of_ne hne_idx with hlt | hgt
              · rcases (show a.length + t = 1 ∨ 2 ≤ a.length + t ∧ a.length + t + 1 < 2 + (Ptop r).length ∨
                    a.length + t + 1 = 2 + (Ptop r).length by omega) with heq1 | ⟨hge2, hlt2⟩ | heq_end
                · rw [heq1] at h00_1
                  have h1 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[2]? = some 1 := by
                    simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by simp),
                        show 2 - ([0, 0] : List ℕ).length = 0 by rfl,
                        List.getElem?_append_left (by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this),
                        List.getElem?_eq_getElem (by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this),
                        hPtop_first]
                  rw [h1] at h00_1; simp at h00_1
                · apply hPtop_no00
                  have hp0 : (Ptop r)[a.length + t - 2]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_0
                    simpa using h00_0
                  have hp1 : (Ptop r)[a.length + t - 2 + 1]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_1
                    simpa [show a.length + t + 1 - 2 = a.length + t - 2 + 1 by omega] using h00_1
                  refine ⟨(Ptop r).take (a.length + t - 2), (Ptop r).drop (a.length + t - 2 + 2), ?_⟩
                  have h2 : ((Ptop r).drop (a.length + t - 2)).take 2 = [0, 0] := by
                    apply List.ext_getElem?
                    intro j
                    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                    · simpa [List.getElem?_take_of_lt (show 0 < 2 by omega), List.getElem?_drop] using hp0
                    · simpa [List.getElem?_take_of_lt (show 1 < 2 by omega), List.getElem?_drop] using hp1
                    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                  calc (Ptop r).take (a.length + t - 2) ++ [0, 0] ++ (Ptop r).drop (a.length + t - 2 + 2)
                      = (Ptop r).take (a.length + t - 2) ++ ((Ptop r).drop (a.length + t - 2)).take 2 ++
                          (Ptop r).drop (a.length + t - 2 + 2) := by rw [h2]
                    _ = (Ptop r).take (a.length + t - 2 + 2) ++ (Ptop r).drop (a.length + t - 2 + 2) := by
                          rw [List.take_add]
                    _ = Ptop r := List.take_append_drop _ _
                · have hp_last : (Ptop r)[(Ptop r).length - 1]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_0
                    simpa [show a.length + t - 2 = (Ptop r).length - 1 by omega] using h00_0
                  have hlen_p : 0 < (Ptop r).length := by
                    have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
                  have hsym := pal_getElem?_symm hPtop_pal hlen_p
                  simp only [Nat.sub_zero] at hsym
                  rw [← hsym, List.getElem?_eq_getElem hlen_p, hPtop_first] at hp_last
                  simp at hp_last
              · rcases (show a.length + t = 3 + (Ptop r).length ∨ 4 + (Ptop r).length ≤ a.length + t by omega) with
                  heq3 | hge4
                · rw [heq3] at h00_1
                  rw [List.getElem?_append_right (by simp; omega)] at h00_1
                  have hsub : 3 + (Ptop r).length + 1 - ([0, 0] ++ Ptop r ++ [0, 0]).length = 0 := by simp; omega
                  rw [hsub] at h00_1
                  have hlen_p : 0 < (Ptop r).length := by
                    have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
                  have h0_take : (((Ptop r).take t).dropLast)[0]? = (Ptop r)[0]? := by
                    have hlt_dl : 0 < (((Ptop r).take t).dropLast).length := by
                      by_contra h0; rw [List.getElem?_eq_none (by omega)] at h00_1; simp at h00_1
                    rw [List.getElem?_eq_getElem hlt_dl, List.getElem_dropLast hlt_dl,
                        List.getElem_take, List.getElem?_eq_getElem hlen_p]
                  rw [h0_take, List.getElem?_eq_getElem hlen_p, hPtop_first] at h00_1
                  simp at h00_1
                · apply hPtop_no00
                  have hdl_in : [0, 0] <:+: ((Ptop r).take t).dropLast := by
                    set off := a.length + t - (4 + (Ptop r).length)
                    have hp0 : (((Ptop r).take t).dropLast)[off]? = some 0 := by
                      rw [List.getElem?_append_right (by simp; omega)] at h00_0
                      have hsub : a.length + t - ([0, 0] ++ Ptop r ++ [0, 0]).length = off := by simp [off]; omega
                      rwa [hsub] at h00_0
                    have hp1 : (((Ptop r).take t).dropLast)[off + 1]? = some 0 := by
                      rw [List.getElem?_append_right (by simp; omega)] at h00_1
                      have hsub : a.length + t + 1 - ([0, 0] ++ Ptop r ++ [0, 0]).length = off + 1 := by
                        simp [off]; omega
                      rw [hsub] at h00_1; exact h00_1
                    refine ⟨(((Ptop r).take t).dropLast).take off, (((Ptop r).take t).dropLast).drop (off + 2), ?_⟩
                    have h2 : ((((Ptop r).take t).dropLast).drop off).take 2 = [0, 0] := by
                      apply List.ext_getElem?
                      intro j
                      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                      · simpa [List.getElem?_take_of_lt (show 0 < 2 by omega), List.getElem?_drop] using hp0
                      · simpa [List.getElem?_take_of_lt (show 1 < 2 by omega), List.getElem?_drop] using hp1
                      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                    calc _ = _ ++ ((((Ptop r).take t).dropLast).drop off).take 2 ++ _ := by rw [h2]
                      _ = (((Ptop r).take t).dropLast).take (off + 2) ++ _ := by rw [List.take_add]
                      _ = _ := List.take_append_drop _ _
                  exact hdl_in.trans ((List.dropLast_prefix _).trans (List.take_prefix _ _)).isInfix
            have hlen := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_cons,
                List.length_nil, List.length_dropLast] at hlen
            omega
      have hmid0 : IsRich (F r (2 * r) ++ Ptop r ++ [0]) := by
        have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
          unfold F; rw [M_lt_k (by omega), Pext_top]
        refine hmid.append_singleton ([0] ++ Ptop r ++ [0, 0] ++ Ptop r ++ [0]) (by simp)
          (by simpa [Ptop2, List.append_assoc] using isPal_append_reverse [0] (Ptop2 r) (Ptop2_isPal hr))
          ⟨[0], by rw [hF_eq]; simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        rw [hF_eq] at hst
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs0
        have hget := congrArg (fun l => l[1]?) hst
        have hlen_p : 0 < (Ptop r).length := by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
        simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, List.append_assoc] at hget
        rw [List.getElem?_append_left hlen_p, List.getElem?_eq_getElem hlen_p, hPtop_first] at hget
        simp at hget
      have hmid00 : IsRich ((F r (2 * r) ++ Ptop r ++ [0]) ++ [0]) := by
        have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
          unfold F; rw [M_lt_k (by omega), Pext_top]
        refine hmid0.append_singleton (F r (2 * r + 1)) (by unfold F; simp)
          (F_isPal hr (2 * r + 1))
          ⟨[], by rw [hF_eq]; unfold F; rw [M_eq_k]; simp [Ptop2, List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        have hlenF : (F r (2 * r + 1)).length = (F r (2 * r) ++ Ptop r ++ [0]).length + 1 := by
          unfold F; rw [M_eq_k, M_lt_k (by omega), Pext_top]; simp [Ptop2]; omega
        simp only [List.length_append] at hlen hlenF
        omega
      have hEq : F r (2 * r + 1) = (F r (2 * r) ++ Ptop r ++ [0]) ++ [0] := by
        unfold F; rw [M_eq_k, M_lt_k (by omega), Pext_top]; simp [Ptop2, List.append_assoc]
      rw [hEq]; exact hmid00

/-- Helper: locate an index `i < (expandWord w).length` inside `w`. -/
lemma expandWord_locate {k : ℕ} {hk : 1 ≤ k} (w : List (Sym k)) {i : ℕ}
    (hi : i < (expandWord k hk w).length) :
    ∃ (p : ℕ) (hp : p < w.length) (d : ℕ) (hd : d < (expandSym k hk (w[p]'hp)).length),
      i = (expandWord k hk (w.take p)).length + d ∧
      (expandWord k hk w)[i]? = some ((expandSym k hk (w[p]'hp))[d]'hd) := by
  induction w generalizing i with
  | nil => simp [expandWord] at hi
  | cons x xs ih =>
    by_cases h1 : i < (expandSym k hk x).length
    · exact ⟨0, by simp, i, h1, by simp [expandWord], by
        simp [expandWord, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]⟩
    · rcases ih (i := i - (expandSym k hk x).length) (by
        simp only [expandWord, List.flatMap_cons, List.length_append] at hi ⊢; omega) with
        ⟨p', hp', d, hd, hpos', hg'⟩
      refine ⟨p' + 1, by simp; omega, d, hd, ?_, ?_⟩
      · simp only [expandWord, List.take_succ_cons, List.flatMap_cons, List.length_append] at hpos' ⊢
        omega
      · simp only [expandWord, List.flatMap_cons, List.getElem?_append_right (show (expandSym k hk x).length ≤ i by omega)]
        exact hg'

/-- Shared reflection helper: for `n ≥ 2 * r + 2`, if `(mid.take t).reverse` is a suffix of
    `F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r)`, then
    `(mid.take t).reverse ++ F r (n - 1) ++ mid.take t` is a unioccurrent palindromic suffix
    of `F r n ++ mid.take t`. -/
lemma F_reflect_suffix {r n : ℕ} (hr : 2 ≤ r) (hn1 : 2 * r + 2 ≤ n)
    {t : ℕ} (ht1 : 1 ≤ t) (htle : t ≤ ((M r (n - (2 * r + 1))).map (tau r)).length)
    (hsuf : (((M r (n - (2 * r + 1))).map (tau r)).take t).reverse <:+
      F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r)) :
    ∃ u, u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ ((M r (n - (2 * r + 1))).map (tau r)).take t ∧
      ¬ (u <:+: (F r n ++ ((M r (n - (2 * r + 1))).map (tau r)).take t).dropLast) := by
  let mid := (M r (n - (2 * r + 1))).map (tau r)
  let u := (mid.take t).reverse ++ F r (n - 1) ++ mid.take t
  refine ⟨u, by simp [u, F], ?_, ?_, ?_⟩
  · simpa [u, List.append_assoc, List.reverse_reverse] using
      isPal_append_reverse (mid.take t).reverse (F r (n - 1)) (F_isPal hr (n - 1))
  · rcases hsuf with ⟨pref, hpref⟩
    refine ⟨pref, ?_⟩
    have hFn_eq : F r n = F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r) ++ F r (n - 1) := by
      have := M_succ_ge_k (r := r) (n := n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      unfold F; rw [this]; simp [List.append_assoc]
    rw [hFn_eq, ← hpref]
    simp [u, mid, List.append_assoc]
  · rintro ⟨a, b, hab⟩
    have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take_of_le htle]; omega)
    rw [List.dropLast_append_of_ne_nil hne_t] at hab
    have hlen_t : (mid.take t).length = t := List.length_take_of_le htle
    have hlen_ab : a.length + t + (F r (n - 1)).length + t + b.length = (F r n).length + t - 1 := by
      have := congrArg List.length hab
      simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_dropLast] at this
      omega
    have htake_F : (F r n ++ (mid.take t).dropLast).take (F r n).length = F r n := List.take_left
    have h1 := congrArg (List.take (F r n).length) hab
    rw [htake_F] at h1
    have hpre_end : (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (F r n).length := by
      simp only [List.length_append, List.length_reverse, hlen_t]; omega
    have h2 : (a ++ u ++ b).take (F r n).length =
        (a ++ (mid.take t).reverse) ++ F r (n - 1) ++
          (mid.take t ++ b).take ((F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length) := by
      have hrew : a ++ u ++ b = (a ++ (mid.take t).reverse ++ F r (n - 1)) ++ (mid.take t ++ b) := by
        simp [u, List.append_assoc]
      rw [hrew, List.take_append, List.take_of_length_le hpre_end]
    rw [h2] at h1
    rcases F_pred_no_interior_occ hr hn1 h1 with hpre0 | hsuf0
    · have hlen0 := congrArg List.length hpre0
      simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen0
      omega
    · have hlen_s := congrArg List.length hsuf0
      have hlen_tb : (F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (mid.take t ++ b).length := by
        simp only [List.length_append, List.length_reverse, hlen_t]; omega
      rw [List.length_take_of_le hlen_tb] at hlen_s
      simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen_s
      omega

/-- Case E sublemma 1: `[0] ++ P r j ++ [0]` does not occur in `F r (2k + 1 + j)` for `j < 2r - 1`. -/
lemma F_no_0P0 {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r - 1) :
    ¬ ([0] ++ P r j ++ [0] <:+: F r (2 * (2 * r + 1) + 1 + j)) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hP_no0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr (by omega) h; omega
  have hFn_rb : F r (2 * k + 1 + j) = renderBlocks r (expandWord k hk (sigmaIter k hk (k + 1 + j) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (k + 1 + j), show 2 * r + 1 + (k + 1 + j) = 2 * k + 1 + j by omega]
  rw [hFn_rb] at hc_Fn
  have hc_no00 : ¬ ([0, 0] <:+: [0] ++ P r j ++ [0]) := by
    rintro ⟨s, u', hsu⟩
    have hlen := congrArg List.length hsu
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hP_pos := P_length_pos hr (show j < 2 * r by omega)
    by_cases hs0 : s.length = 0
    · have hget := congrArg (fun l => l[1]?) hsu
      have hs : s = [] := List.eq_nil_of_length_eq_zero hs0
      subst hs; simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
      rw [List.getElem?_append_left hP_pos] at hget
      exact hP_no0 (List.mem_of_getElem? hget.symm)
    · have hget := congrArg (fun l => l[s.length]?) hsu
      have hl : (s ++ [0, 0] ++ u')[s.length]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [hl, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hget
      exact hP_no0 (List.mem_of_getElem? hget.symm)
  rcases factor_no_zero_zero_in_block hr hc_Fn hc_no00 with hle1 | ⟨b, hb_mem, hsub⟩
  · simp at hle1
  · have h1_in : 1 ∈ blockWord r b := by
      have hmem1 : 1 ∈ [0] ++ P r j ++ [0] := by
        have := P_getElem_zero hr (show j < 2 * r by omega)
        have h := List.getElem_mem (P_length_pos hr (show j < 2 * r by omega))
        rw [this] at h; simp [h]
      have h := hsub.subset hmem1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h0 | hb') | h0
      · omega
      · exact hb'
      · omega
    have hb1 : b.1 = false := by
      cases h1 : b.1 with
      | false => rfl
      | true =>
        exfalso; unfold blockWord at h1_in; simp [h1] at h1_in
        rcases h1_in with ⟨a, ha, htau⟩
        have hlt := Pext_mem_lt hr ha
        unfold tau at htau; split_ifs at htau <;> omega
    unfold expandWord at hb_mem; rw [List.mem_flatMap] at hb_mem
    rcases hb_mem with ⟨x, hx_mem, hb_x⟩
    have hbounds := sigmaIter_A_mem_bounds k hk (k + 1 + j)
    cases x with
    | B => simp [expandSym] at hb_x; rcases hb_x with rfl | rfl <;> simp at hb1
    | beta i => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
    | alpha i =>
      have hi_lt : i.val < j := by have := hbounds.2.2 i hx_mem; omega
      simp [expandSym] at hb_x; rw [hb_x] at hsub
      have hle := hsub.length_le
      unfold blockWord at hle
      simp only [Bool.false_eq_true, ↓reduceIte, Pext_lt (show i.val < 2 * r by omega),
          List.length_append, List.length_cons, List.length_nil] at hle
      have hlt_P := Pext_length_strictMono hr hi_lt (show j < 2 * r + 1 by omega)
      rw [Pext_lt (by omega), Pext_lt (by omega)] at hlt_P
      omega
    | A =>
      simp [expandSym] at hb_x
      have hb_eq : b = (false, ⟨2 * r, by omega⟩) := by rcases hb_x with rfl | rfl <;> rfl
      rw [hb_eq] at hsub
      have hbw : [0] ++ blockWord r (false, ⟨2 * r, by omega⟩) ++ [0] =
          [0] ++ R r ++ [0] ++ R r ++ [0] := by
        unfold blockWord; simp [Pext_top, Ptop, List.append_assoc]
      rw [hbw] at hsub
      have hP_lt_R : (P r j).length < (R r).length := by
        have := Pext_length_strictMono hr (show j < 2 * r - 1 by omega) (by omega)
        rw [Pext_lt (by omega), Pext_lt (by omega), P_last hr] at this; exact this
      have hR_no0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
      rcases hsub with ⟨s, u', hsu⟩
      have h0_1 : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length]? = some 0 := by
        rw [← hsu, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have h0_2 : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length + (P r j).length + 1]? = some 0 := by
        rw [← hsu, List.append_assoc, List.getElem?_append_right (by omega),
            show s.length + (P r j).length + 1 - s.length = (P r j).length + 1 by omega,
            List.getElem?_append_left (by simp),
            List.getElem?_append_right (by simp)]
        have hsub0 : (P r j).length + 1 - ([0] ++ P r j).length = 0 := by simp
        rw [hsub0]; rfl
      have hzero_locs : ∀ q, ([0] ++ R r ++ [0] ++ R r ++ [0])[q]? = some 0 →
          q = 0 ∨ q = (R r).length + 1 ∨ q = 2 * (R r).length + 2 := by
        intro q hq
        by_contra hne
        have hq_lt : q < ([0] ++ R r ++ [0] ++ R r ++ [0]).length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hq; simp at hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hq_lt
        rcases (show (1 ≤ q ∧ q < 1 + (R r).length) ∨
            (2 + (R r).length ≤ q ∧ q < 2 + 2 * (R r).length) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hq
          exact hR_no0 (List.mem_of_getElem? hq)
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hq
          exact hR_no0 (List.mem_of_getElem? hq)
      rcases hzero_locs _ h0_1 with h1 | h1 | h1 <;>
        rcases hzero_locs _ h0_2 with h2 | h2 | h2 <;> omega

/-- Case E sublemma 2: `[0, 0] ++ R r ++ [0, 0]` does not occur in `F r (2k + 1 + (2r - 1))`. -/
lemma F_no_00R00 {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([0, 0] ++ R r ++ [0, 0] <:+: F r (2 * (2 * r + 1) + 1 + (2 * r - 1))) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hFn_rb : F r (2 * k + 1 + (2 * r - 1)) =
      renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k - 1) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k - 1),
        show 2 * r + 1 + (2 * k - 1) = 2 * k + 1 + (2 * r - 1) by omega]
  rw [hFn_rb] at hc_Fn
  rcases hc_Fn with ⟨s, u', hsu⟩
  have hrb_one : [0, 0] ++ R r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r - 1, by omega⟩)] ++ [0, 0] := by
    simp [renderBlocks, blockWord, Pext_lt (show 2 * r - 1 < 2 * r by omega), P_last hr]
  rw [hrb_one] at hsu
  rcases infix_renderBlocks_parse hr hsu with ⟨idx, _, _, htake⟩
  simp only [List.length_singleton] at htake
  have hmem_b : (false, ⟨2 * r - 1, by omega⟩) ∈ expandWord k hk (sigmaIter k hk (2 * k - 1) [.A]) := by
    have h1 : (false, ⟨2 * r - 1, by omega⟩) ∈ ((expandWord k hk (sigmaIter k hk (2 * k - 1) [.A])).drop idx).take 1 := by
      rw [htake]; simp
    exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  unfold expandWord at hmem_b; rw [List.mem_flatMap] at hmem_b
  rcases hmem_b with ⟨x, hx_mem, hbx⟩
  have hbounds := sigmaIter_A_mem_bounds k hk (2 * k - 1)
  cases x with
  | A => simp [expandSym, Prod.mk.injEq, Fin.ext_iff, k] at hbx; omega
  | B => simp [expandSym] at hbx
  | beta i => simp [expandSym] at hbx
  | alpha i =>
    simp [expandSym, Prod.mk.injEq, Fin.ext_iff] at hbx
    have := hbounds.2.2 i hx_mem; omega

/-- Case E sublemma 3: `[r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1]` does not occur in `F r (2k + 1 + 2r)`. -/
lemma F_no_r100Ptop00r1 {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1] <:+: F r (2 * (2 * r + 1) + 1 + 2 * r)) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hFn_rb : F r (2 * k + 1 + 2 * r) =
      renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k),
        show 2 * r + 1 + 2 * k = 2 * k + 1 + 2 * r by omega]
  have hrb_one : [0, 0] ++ Ptop r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0] := by
    simp [renderBlocks, blockWord, Pext_top]
  rcases hc_Fn with ⟨s, u', hsu⟩
  have hsu' : (s ++ [r + 1]) ++ (renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0]) ++
      ([r + 1] ++ u') = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k) [.A])) ++ [0, 0] := by
    rw [← hFn_rb, ← hsu, ← hrb_one]; simp [List.append_assoc]
  rcases infix_renderBlocks_parse hr hsu' with ⟨idx', _, hpos_idx', htake_idx'⟩
  simp only [List.length_singleton] at htake_idx'
  set z2k := sigmaIter k hk (2 * k) [.A]
  set bs2k := expandWord k hk z2k
  have hidx'_lt : idx' < bs2k.length := by
    by_contra hge
    have hle : bs2k.length ≤ idx' := by omega
    have : (bs2k.drop idx').take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
    rw [this] at htake_idx'; simp at htake_idx'
  have hno_alast : Sym.alpha ⟨2 * r, by omega⟩ ∉ z2k := fun h => by
    have := (sigmaIter_A_mem_bounds k hk (2 * k)).2.2 ⟨2 * r, by omega⟩ h; simp at this; omega
  rcases expandWord_locate z2k hidx'_lt with ⟨p, hp, d, hd, hpos_p, hg_p⟩
  have hbs_idx' : bs2k[idx']'hidx'_lt = (false, ⟨2 * r, by omega⟩) := by
    have h1 : (bs2k.drop idx').take 1 = [bs2k[idx']'hidx'_lt] := by
      rw [List.drop_eq_getElem_cons hidx'_lt]; rfl
    rw [h1] at htake_idx'; exact (List.cons.inj htake_idx').1
  rw [show expandWord k hk z2k = bs2k from rfl, List.getElem?_eq_getElem hidx'_lt, hbs_idx'] at hg_p
  have heq_p := Option.some.inj hg_p
  have hk1_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨2 * r, by omega⟩ := Fin.ext (by simp [k])
  have hzp_A : z2k[p]'hp = .A := by
    cases hzp : z2k[p]'hp with
    | A => rfl
    | B =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at heq_p
    | beta i =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      have : d = 0 := by omega
      subst this; simp at heq_p
    | alpha i =>
      exfalso
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      have : d = 0 := by omega
      subst this; simp at heq_p
      have h2r : 2 * r < k := by omega
      have hi_eq : i = ⟨2 * r, h2r⟩ := Fin.ext (by rw [← heq_p])
      subst hi_eq; exact hno_alast (hzp ▸ List.getElem_mem hp)
  simp only [hzp_A, expandSym, List.length_cons, List.length_nil] at hd
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hg1 : bs2k[idx' + 1]? = some (false, ⟨2 * r, by omega⟩) := by
      have h := flatMap_getElem?_at (expandSym k hk) z2k hp (d := 1) (by rw [hzp_A]; simp [expandSym])
      change bs2k[(expandWord k hk (z2k.take p)).length + 1]? = _ at h
      rw [show (expandWord k hk (z2k.take p)).length + 1 = idx' + 1 by omega] at h
      simpa [hzp_A, expandSym, hk1_eq] using h
    have hidx'1_lt : idx' + 1 < bs2k.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hg1; simp at hg1
    have hbs_next : bs2k[idx' + 1]'hidx'1_lt = (false, ⟨2 * r, by omega⟩) :=
      getElem_of_getElem?_eq_some hidx'1_lt hg1
    have hbp_next : blockPos r bs2k (idx' + 1) = s.length + 1 + 2 + (Ptop r).length := by
      rw [blockPos_succ r hidx'_lt, ← hpos_idx', hbs_idx']
      simp [blockWord, Pext_top]
    have h1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k (idx' + 1) + 2]? = some 1 := by
      have hsp : renderBlocks r bs2k = renderBlocks r (bs2k.take (idx' + 1)) ++
          ([0, 0] ++ blockWord r (bs2k[idx' + 1]'hidx'1_lt)) ++ renderBlocks r (bs2k.drop (idx' + 2)) := by
        have h1 : bs2k = bs2k.take (idx' + 1) ++ [bs2k[idx' + 1]'hidx'1_lt] ++ bs2k.drop (idx' + 2) := by
          rw [← List.take_succ_eq_append_getElem hidx'1_lt, List.take_append_drop]
        conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
        simp [List.append_assoc]
      rw [hsp]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (by unfold blockPos; omega)]
      have hsub : blockPos r bs2k (idx' + 1) + 2 - (renderBlocks r (bs2k.take (idx' + 1))).length = 2 := by
        unfold blockPos; omega
      rw [hsub]; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (blockWord_length_pos hr _),
          List.getElem?_eq_getElem (blockWord_length_pos hr _), blockWord_getElem_zero hr, hbs_next]; rfl
    have hr1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k (idx' + 1) + 2]? = some (r + 1) := by
      rw [← hsu', hbp_next, List.append_assoc, List.getElem?_append_right (by simp; omega)]
      have hsub : s.length + 1 + 2 + (Ptop r).length + 2 - (s ++ [r + 1]).length =
          (renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0]).length := by
        rw [← hrb_one]; simp; omega
      rw [hsub, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [h1_at] at hr1_at; simp at hr1_at; omega
  · have hidx'_pos : 0 < idx' := by omega
    have hlt1 : idx' - 1 < bs2k.length := by omega
    have hg0 : bs2k[idx' - 1]? = some (false, ⟨2 * r, by omega⟩) := by
      have h := flatMap_getElem?_at (expandSym k hk) z2k hp (d := 0) (by rw [hzp_A]; simp [expandSym])
      change bs2k[(expandWord k hk (z2k.take p)).length + 0]? = _ at h
      rw [show (expandWord k hk (z2k.take p)).length + 0 = idx' - 1 by omega] at h
      simpa [hzp_A, expandSym, hk1_eq] using h
    have hbs_prev : bs2k[idx' - 1]'hlt1 = (false, ⟨2 * r, by omega⟩) :=
      getElem_of_getElem?_eq_some hlt1 hg0
    have h1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k idx' - 1]? = some 1 := by
      have hsp : renderBlocks r bs2k = renderBlocks r (bs2k.take (idx' - 1)) ++
          ([0, 0] ++ blockWord r (bs2k[idx' - 1]'hlt1)) ++ renderBlocks r (bs2k.drop idx') := by
        have h1 : bs2k = bs2k.take (idx' - 1) ++ [bs2k[idx' - 1]'hlt1] ++ bs2k.drop idx' := by
          have h := List.take_append_drop ((idx' - 1) + 1) bs2k
          rw [List.take_succ_eq_append_getElem hlt1, show idx' - 1 + 1 = idx' by omega] at h
          exact h.symm
        conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
        simp [List.append_assoc]
      have hbp_s : blockPos r bs2k idx' = (renderBlocks r (bs2k.take (idx' - 1))).length + 2 +
          (blockWord r (bs2k[idx' - 1]'hlt1)).length := by
        have h := blockPos_succ r hlt1; rw [show idx' - 1 + 1 = idx' by omega] at h; unfold blockPos at h; exact h
      rw [hsp]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (by have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega)]
      have hsub : blockPos r bs2k idx' - 1 - (renderBlocks r (bs2k.take (idx' - 1))).length =
          2 + ((blockWord r (bs2k[idx' - 1]'hlt1)).length - 1) := by
        have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega
      rw [hsub]
      have hstep2 : ∀ (l : List ℕ) (a b m : ℕ), (a :: b :: l)[2 + m]? = l[m]? := by
        intro l a b m; rw [Nat.add_comm]; rfl
      simp only [List.cons_append, List.nil_append]
      rw [hstep2, List.getElem?_append_left (by have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega)]
      have hpal_b : IsPal (blockWord r (bs2k[idx' - 1]'hlt1)) := by
        rw [hbs_prev]; unfold blockWord; simpa [Pext_top] using Ptop_isPal hr
      have hsym := pal_getElem?_symm hpal_b (blockWord_length_pos hr (bs2k[idx' - 1]'hlt1))
      simp only [Nat.sub_zero] at hsym
      rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr _), blockWord_getElem_zero hr, hbs_prev]; rfl
    have hr1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k idx' - 1]? = some (r + 1) := by
      rw [← hsu', ← hpos_idx']
      have hlen_s : (s ++ [r + 1]).length - 1 = s.length := by simp
      rw [hlen_s, List.append_assoc, List.getElem?_append_left (by simp),
          List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [h1_at] at hr1_at; simp at hr1_at; omega

/-- Case E sublemma 4 (`j ≥ 2r + 1`): centered palindrome `c = w_e.reverse ++ M r j ++ w_e`
    cannot occur in `F r (2k + 1 + j + 1)` with its `F r j` starting strictly before `split_pos - 2`. -/
lemma F_isRich_step_E_jk {r j d_min : ℕ} (hr : 2 ≤ r) (hjk : 2 * r + 1 ≤ j)
    (hd_lt : d_min < 2 * Lval r j) (hd_ge2 : Lval r j + 2 ≤ d_min)
    (hd_ne : ([0, 0] ++ M r j ++ [0, 0] ++ (M r (2 * r + 1 + j)).map (tau r))[d_min]? ≠
      ([0, 0] ++ M r (2 * (2 * r + 1) + j))[d_min]?)
    {pre suf : List ℕ}
    (hc_n1 : pre ++ ((([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)).reverse ++
      M r j ++ ([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)) ++ suf =
      F r (2 * (2 * r + 1) + 1 + j + 1))
    (hc_start_lt : pre.length + (d_min - Lval r j - 1) <
      (F r (2 * (2 * r + 1) + 1 + j)).length + (M r (2 * r + 1 + j)).length) :
    False := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  set n := 2 * k + 1 + j
  set m' := k + j
  set e := d_min - Lval r j + 1
  have he_ge3 : 3 ≤ e := by omega
  have he_lt_m : e ≤ (M r m').length + 2 := by
    have := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at this
    unfold Lval at this hd_lt hd_ge2; omega
  let w_e := ([0, 0] ++ (M r m').map (tau r)).take e
  have hwe_len : w_e.length = e := List.length_take_of_le (by simp; omega)
  let c := w_e.reverse ++ M r j ++ w_e
  have hc_len : c.length = 2 * e + (M r j).length := by simp [c, hwe_len]; omega
  have hwe_starts00 : w_e = [0, 0] ++ ((M r m').map (tau r)).take (e - 2) := by
    simp only [w_e]
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp
  set c_start := pre.length + (e - 2)
  have hc_start_lt' : c_start < (F r n).length + (M r m').length := by
    have : e - 2 = d_min - Lval r j - 1 := by omega
    rw [← this] at hc_start_lt; exact hc_start_lt
  have hpre_Fj_eq : (pre ++ (((M r m').map (tau r)).take (e - 2)).reverse) ++
      F r j ++
      (((M r m').map (tau r)).take (e - 2) ++ suf) = F r (n + 1) := by
    have hc_sp : c = (((M r m').map (tau r)).take (e - 2)).reverse ++ F r j ++
        ((M r m').map (tau r)).take (e - 2) := by
      simp only [c, F, hwe_starts00, List.reverse_append, List.append_assoc]; rfl
    have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
    rw [← hc_n1', hc_sp]; simp [List.append_assoc]
  have hlen_preFj : (pre ++ (((M r m').map (tau r)).take (e - 2)).reverse).length = c_start := by
    simp only [List.length_append, List.length_reverse, List.length_take, List.length_map, c_start]
    rw [min_eq_left (by omega)]
  set d := j - k
  have hFj_rb : F r j = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r d, show 2 * r + 1 + d = j by omega]
  have hFn1_rb : F r (n + 1) = renderBlocks r (expandWord k hk (sigmaIter k hk d (sigmaIter k hk (2 * k + 2) [.A]))) ++ [0, 0] := by
    rw [← sigmaIter_add, ← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (d + (2 * k + 2)),
        show 2 * r + 1 + (d + (2 * k + 2)) = n + 1 by omega]
  rw [hFj_rb, hFn1_rb] at hpre_Fj_eq
  rcases infix_renderBlocks_parse hr hpre_Fj_eq with ⟨t_b, _, hpos_b, htake_b⟩
  set z_big := sigmaIter k hk d (sigmaIter k hk (2 * k + 2) [.A])
  set z_small := sigmaIter k hk d [.A]
  have hsp_b : (expandWord k hk z_big).take t_b ++ expandWord k hk z_small ++
      (expandWord k hk z_big).drop (t_b + (expandWord k hk z_small).length) = expandWord k hk z_big := by
    calc _ = (expandWord k hk z_big).take t_b ++ ((expandWord k hk z_big).drop t_b).take _ ++ _ := by rw [htake_b]
      _ = (expandWord k hk z_big).take (t_b + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  have hz_big_v : ValidZ k hk z_big := validZ_sigmaIter d (validZ_sigmaIter (2 * k + 2) (validZ_A k hk))
  have hz_small_v : ValidZ k hk z_small := validZ_sigmaIter d (validZ_A k hk)
  rcases expandWord_infix_parse hz_big_v hz_small_v hsp_b with ⟨t_s, _, hpos_s, htake_s⟩
  have hsp_s : z_big.take t_s ++ z_small ++ z_big.drop (t_s + z_small.length) = z_big := by
    calc _ = z_big.take t_s ++ (z_big.drop t_s).take _ ++ _ := by rw [htake_s]
      _ = z_big.take (t_s + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  rcases sigmaIter_infix_parse d (validZ_sigmaIter (2 * k + 2) (validZ_A k hk)) (validZ_A k hk) hsp_s with
    ⟨idx, _, hpos_idx, htake_idx⟩
  simp only [List.length_singleton] at htake_idx
  set z2k2 := sigmaIter k hk (2 * k + 2) [.A]
  have hidx_lt : idx < z2k2.length := by
    by_contra hge
    have hle : z2k2.length ≤ idx := by omega
    have : (z2k2.drop idx).take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
    rw [this] at htake_idx; simp at htake_idx
  have hidx_A : z2k2[idx]? = some .A := by
    rw [List.getElem?_eq_getElem hidx_lt]
    have h1 : (z2k2.drop idx).take 1 = [z2k2[idx]'hidx_lt] := by
      rw [List.drop_eq_getElem_cons hidx_lt]; rfl
    rw [h1] at htake_idx; exact congrArg some (List.cons.inj htake_idx).1
  have hc_start_pi : c_start = (piWord r (sigmaIter k hk d (z2k2.take idx))).length := by
    have hts_eq : t_s = (sigmaIter k hk d (z2k2.take idx)).length := by
      have hts_le : t_s ≤ z_big.length := by
        by_contra hgt
        rw [List.take_of_length_le (by omega)] at hsp_s
        have := congrArg List.length hsp_s
        have hpos := List.length_pos_iff_ne_nil.mpr hz_small_v.nonempty
        simp at this; omega
      rw [List.length_take_of_le hts_le] at hpos_idx; exact hpos_idx
    have htake_s_eq : z_big.take t_s = sigmaIter k hk d (z2k2.take idx) := by
      have hsp3 : z_big = sigmaIter k hk d (z2k2.take idx) ++ sigmaIter k hk d (z2k2.drop idx) := by
        rw [← sigmaIter_append, List.take_append_drop]
      rw [hsp3, hts_eq, List.take_left]
    rw [htake_s_eq] at hpos_s
    have htb_eq : t_b = (expandWord k hk (sigmaIter k hk d (z2k2.take idx))).length := by
      rw [List.length_take_of_le (by omega)] at hpos_s; exact hpos_s
    have htake_b_eq : (expandWord k hk z_big).take t_b = expandWord k hk (sigmaIter k hk d (z2k2.take idx)) := by
      have hsp3 : expandWord k hk z_big =
          expandWord k hk (sigmaIter k hk d (z2k2.take idx)) ++
          expandWord k hk (sigmaIter k hk d (z2k2.drop idx)) := by
        rw [← expandWord_append, ← sigmaIter_append, List.take_append_drop]
      rw [hsp3, htb_eq, List.take_left]
    rw [← hlen_preFj, hpos_b]; unfold blockPos; rw [htake_b_eq, piWord_eq_renderBlocks]
  have hidx_ne_mid : idx ≠ (sigmaIter k hk (2 * k + 1) [.A]).length + (sigmaIter k hk k [.A]).length := by
    intro hmid_eq
    have hdecomp_2k2 : z2k2 = sigmaIter k hk (2 * k + 1) [.A] ++
        (sigmaIter k hk k [.A]).map flipSym ++ [.A] ++
        (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A] := by
      have h1 := sigmaIter_A_decomp_2k1 k hk
      have h2 := sigmaIter_A_decomp_k_succ k hk
      calc z2k2 = sigmaList k hk (sigmaIter k hk (2 * k + 1) [.A]) := rfl
        _ = sigmaList k hk (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++
              sigmaIter k hk (2 * k) [.A]) := by rw [h1]
        _ = sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk (k + 1) [.A]).map flipSym ++
              sigmaIter k hk (2 * k + 1) [.A] := by
            simp [sigmaList_append, sigmaList_map_flip, sigmaIter]
        _ = sigmaIter k hk (2 * k + 1) [.A] ++
              (sigmaIter k hk k [.A] ++ [Sym.B] ++ sigmaIter k hk k [.A]).map flipSym ++
              sigmaIter k hk (2 * k + 1) [.A] := by rw [h2]
        _ = _ := by simp [flipSym, List.append_assoc]
    have htake_mid : z2k2.take idx =
        sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym := by
      rw [hdecomp_2k2]
      have hrew : sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ [.A] ++
          (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A] =
          (sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym) ++
          ([.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A]) := by
        simp [List.append_assoc]
      rw [hrew, show idx = (sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym).length by
        simp [hmid_eq], List.take_left]
    rw [htake_mid, sigmaIter_append, piWord_append, List.length_append,
        ← sigmaIter_add, sigmaIter_map_flip, piWord_map_flip, List.length_map,
        ← sigmaIter_add] at hc_start_pi
    have hlen1 : (piWord r (sigmaIter k hk (d + (2 * k + 1)) [.A])).length = Lval r n := by
      have := congrArg List.length (piWord_sigmaIter_A_F r (d + (2 * k + 1)))
      rw [show 2 * r + 1 + (d + (2 * k + 1)) = n by omega] at this
      unfold F at this; unfold Lval; simp at this; omega
    have hlen2 : (piWord r (sigmaIter k hk (d + k) [.A])).length = Lval r m' := by
      have := congrArg List.length (piWord_sigmaIter_A_F r (d + k))
      rw [show 2 * r + 1 + (d + k) = m' by omega] at this
      unfold F at this; unfold Lval; simp at this; omega
    rw [hlen1, hlen2] at hc_start_pi
    unfold F at hc_start_lt'; unfold Lval at hc_start_pi
    simp at hc_start_lt'; omega
  have hS2_eq : ([0, 0] ++ M r (2 * k + j))[d_min]? = (F r (j + 1))[d_min]? := by
    rcases M_prefix_le hr (show j + 1 ≤ 2 * k + j by omega) with ⟨rest, hrest⟩
    have hlen_j1 : d_min < ([0, 0] ++ M r (j + 1)).length := by
      have h1 := Lval_succ_ge_k (r := r) (n := j) hjk
      unfold Lval at h1 hd_lt; simp; omega
    rw [← hrest, ← List.append_assoc, List.getElem?_append_left hlen_j1]
    unfold F; rw [List.getElem?_append_left hlen_j1]
  have hS1_eq : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d_min]? = w_e[e - 1]? := by
    have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
        List.getElem?_append_right (by omega), hlen_j,
        show d_min - Lval r j = e - 1 by omega]
    simp [w_e, List.getElem?_take_of_lt (by omega : e - 1 < e)]
  rcases sigmaIter_A_2k2_every_A_except_mid k hk hidx_A hidx_ne_mid with
    ⟨hnext1, hnext2⟩ | ⟨hge2, hprev2, hprev1⟩
  · have htake3 : (z2k2.drop idx).take 3 = [.A, .beta ⟨0, hk⟩, .A] := by
      apply List.ext_getElem?; intro q
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | hq
      · simpa [List.getElem?_take_of_lt (show 0 < 3 by omega), List.getElem?_drop] using hidx_A
      · simpa [List.getElem?_take_of_lt (show 1 < 3 by omega), List.getElem?_drop] using hnext1
      · simpa [List.getElem?_take_of_lt (show 2 < 3 by omega), List.getElem?_drop] using hnext2
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hsp_z : z2k2 = z2k2.take idx ++ [.A, .beta ⟨0, hk⟩, .A] ++ z2k2.drop (idx + 3) := by
      calc z2k2 = z2k2.take (idx + 3) ++ z2k2.drop (idx + 3) := (List.take_append_drop _ _).symm
        _ = z2k2.take idx ++ (z2k2.drop idx).take 3 ++ z2k2.drop (idx + 3) := by rw [List.take_add]
        _ = _ := by rw [htake3]
    have hFn1_get : (F r (n + 1))[c_start + d_min]? = (F r (j + 1))[d_min]? := by
      have h1 : F r (n + 1) = piWord r (sigmaIter k hk d (z2k2.take idx)) ++
          piWord r (sigmaIter k hk (d + 1) [.A]) ++
          (piWord r (sigmaIter k hk d (z2k2.drop (idx + 3))) ++ [0, 0]) := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          rw [this, ← sigmaIter_add]
        rw [hFn1_rb, ← piWord_eq_renderBlocks]
        conv_lhs => rw [show z_big = sigmaIter k hk d z2k2 from rfl, hsp_z]
        rw [sigmaIter_append, sigmaIter_append, hA1, piWord_append, piWord_append]
        simp [List.append_assoc]
      have hlt_pi : d_min < (piWord r (sigmaIter k hk (d + 1) [.A])).length := by
        have hlen := congrArg List.length (piWord_sigmaIter_A_F r (d + 1))
        rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at hlen
        change (piWord r (sigmaIter k hk (d + 1) [.A]) ++ [0, 0]).length = (F r (j + 1)).length at hlen
        have h2 := Lval_succ_ge_k (r := r) (n := j) hjk
        unfold F at hlen; unfold Lval at h2 hd_lt; simp at hlen; omega
      rw [h1, List.append_assoc, List.getElem?_append_right (by omega), ← hc_start_pi,
          Nat.add_sub_cancel_left, List.getElem?_append_left hlt_pi]
      have hFj1 := piWord_sigmaIter_A_F r (d + 1)
      rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at hFj1
      rw [← hFj1, List.getElem?_append_left hlt_pi]
    have hc_get : (F r (n + 1))[c_start + d_min]? = w_e[e - 1]? := by
      have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
      rw [← hc_n1', List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : c_start + d_min - pre.length = 2 * e + (M r j).length - 1 := by
        have hLv : Lval r j = (M r j).length + 2 := rfl
        dsimp only [c_start, e]; omega
      rw [List.getElem?_append_left (by rw [hc_len]; omega), hsub]
      dsimp only [c]
      rw [List.append_assoc, List.getElem?_append_right (by simp [hwe_len]; omega),
          List.length_reverse, hwe_len,
          show 2 * e + (M r j).length - 1 - e = (M r j).length + (e - 1) by omega,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [hFn1_get, ← hS2_eq] at hc_get
    exact hd_ne (hS1_eq.trans hc_get.symm)
  · have htake3 : (z2k2.drop (idx - 2)).take 3 = [.A, .beta ⟨0, hk⟩, .A] := by
      apply List.ext_getElem?; intro q
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | hq
      · simpa [List.getElem?_take_of_lt (show 0 < 3 by omega), List.getElem?_drop] using hprev2
      · simpa [List.getElem?_take_of_lt (show 1 < 3 by omega), List.getElem?_drop, show idx - 2 + 1 = idx - 1 by omega] using hprev1
      · simpa [List.getElem?_take_of_lt (show 2 < 3 by omega), List.getElem?_drop, show idx - 2 + 2 = idx by omega] using hidx_A
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hsp_z : z2k2 = z2k2.take (idx - 2) ++ [.A, .beta ⟨0, hk⟩, .A] ++ z2k2.drop (idx + 1) := by
      have hidx_eq : idx - 2 + 3 = idx + 1 := by omega
      calc z2k2 = z2k2.take (idx + 1) ++ z2k2.drop (idx + 1) := (List.take_append_drop _ _).symm
        _ = z2k2.take (idx - 2 + 3) ++ z2k2.drop (idx + 1) := by rw [hidx_eq]
        _ = z2k2.take (idx - 2) ++ (z2k2.drop (idx - 2)).take 3 ++ z2k2.drop (idx + 1) := by rw [List.take_add]
        _ = _ := by rw [htake3]
    set P_start := (piWord r (sigmaIter k hk d (z2k2.take (idx - 2)))).length
    have hP_start_eq : P_start + Lval r (j + 1) = c_start + Lval r j := by
      have htk : z2k2.take idx = z2k2.take (idx - 2) ++ [.A, .beta ⟨0, hk⟩] := by
        have h1 : (z2k2.drop (idx - 2)).take 2 = [.A, .beta ⟨0, hk⟩] := by
          have := congrArg (List.take 2) htake3
          simpa [List.take_take] using this
        calc z2k2.take idx = z2k2.take (idx - 2 + 2) := by congr 1; omega
          _ = z2k2.take (idx - 2) ++ (z2k2.drop (idx - 2)).take 2 := List.take_add
          _ = _ := by rw [h1]
      rw [htk, sigmaIter_append, piWord_append, List.length_append] at hc_start_pi
      have hlen_Ab : (piWord r (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])).length + Lval r j = Lval r (j + 1) := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩] ++ sigmaIter k hk d [.A] = sigmaIter k hk (d + 1) [.A] := by
          rw [← sigmaIter_append]
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          simpa [← sigmaIter_add] using congrArg (sigmaIter k hk d) this
        have h1 := congrArg (fun l => (piWord r l).length) hA1
        rw [piWord_append, List.length_append] at h1
        have hlen_j : (piWord r (sigmaIter k hk d [.A])).length = Lval r j := by
          have := congrArg List.length (piWord_sigmaIter_A_F r d)
          rw [show 2 * r + 1 + d = j by omega] at this; unfold F at this; unfold Lval; simp at this; omega
        have hlen_j1 : (piWord r (sigmaIter k hk (d + 1) [.A])).length = Lval r (j + 1) := by
          have := congrArg List.length (piWord_sigmaIter_A_F r (d + 1))
          rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at this; unfold F at this; unfold Lval; simp at this; omega
        omega
      omega
    have ha0_eq_P : pre.length = P_start + ((F r (j + 1)).length - 1 - d_min) := by
      have hlenF1 : (F r (j + 1)).length = Lval r (j + 1) + 2 := by unfold F Lval; simp
      have hLj1 : 2 * Lval r j ≤ Lval r (j + 1) := by
        have := Lval_succ_ge_k (r := r) (n := j) hjk; omega
      omega
    have hFn1_get : (F r (n + 1))[pre.length]? = (F r (j + 1))[d_min]? := by
      have h1' : F r (n + 1) = piWord r (sigmaIter k hk d (z2k2.take (idx - 2))) ++
          F r (j + 1) ++
          (piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0]).drop 2 := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          rw [this, ← sigmaIter_add]
        have hFj1 : F r (j + 1) = piWord r (sigmaIter k hk (d + 1) [.A]) ++ [0, 0] := by
          rw [piWord_sigmaIter_A_F r (d + 1), show 2 * r + 1 + (d + 1) = j + 1 by omega]
        have hrest00 : [0, 0] ++ (piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0]).drop 2 =
            piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0] := by
          cases hrem : sigmaIter k hk d (z2k2.drop (idx + 1)) with
          | nil => rfl
          | cons x xs =>
            simp only [piWord, List.flatMap_cons, List.append_assoc]
            cases x <;> simp [piBlock]
        rw [hFn1_rb, ← piWord_eq_renderBlocks]
        conv_lhs => rw [show z_big = sigmaIter k hk d z2k2 from rfl, hsp_z]
        simp only [sigmaIter_append, piWord_append, hA1, hFj1, List.append_assoc]
        rw [hrest00]
      have hlt_F1 : d_min < (F r (j + 1)).length := by
        have := Lval_succ_ge_k (r := r) (n := j) hjk
        unfold F Lval at *; simp; omega
      rw [h1', ha0_eq_P, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      exact (pal_getElem?_symm (F_isPal hr (j + 1)) hlt_F1).symm
    have hc_get : (F r (n + 1))[pre.length]? = w_e[e - 1]? := by
      have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
      rw [← hc_n1', List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by rw [hc_len]; omega)]
      dsimp only [c]
      rw [List.append_assoc, List.getElem?_append_left (by simp [hwe_len]; omega),
          List.getElem?_eq_getElem (by simp [hwe_len]; omega), List.getElem_reverse,
          List.getElem?_eq_getElem (by omega)]
      simp [hwe_len]
    rw [hFn1_get, ← hS2_eq] at hc_get
    exact hd_ne (hS1_eq.trans hc_get.symm)

/-- Case E of `F_isRich` (`n ≥ 2k + 1`). -/
lemma F_isRich_step_E {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * (2 * r + 1) + 1 ≤ n) (ih : IsRich (F r n)) :
    IsRich (F r n ++ (M r (n - (2 * r + 1))).map (tau r)) ∧
      ¬ ((M r (n - (2 * r + 1))).map (tau r) <:+: (F r n ++ (M r (n - (2 * r + 1))).map (tau r)).dropLast) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  let mid := (M r (n - k)).map (tau r)
  set j := n - 2 * k - 1
  set m' := n - k - 1
  have hj_eq : n = 2 * k + 1 + j := by omega
  have hm'_eq : m' = k + j := by omega
  have hF_succ : F r (n + 1) = F r n ++ mid ++ (F r n).reverse := by
    rw [F_isPal hr n]; unfold F mid; rw [M_succ_ge_k (by omega)]; simp [k, List.append_assoc]
  have hmid_decomp : mid = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) := by
    have h1 := M_succ_ge_k (r := r) (n := m') (by omega)
    rw [show m' + 1 = n - k by omega, show m' - (2 * r + 1) = j by omega] at h1
    show (M r (n - k)).map (tau r) = _
    rw [h1]
    simp [List.map_append, List.map_map, Function.comp_def, tau_zero, tau_invol, List.append_assoc]
  have hex_mis := wing_mismatch_exists hr j (n - 1) m' (by omega) (by omega)
  classical
  let d_min := Nat.find hex_mis
  have hd_spec := Nat.find_spec hex_mis
  have hd_lt : d_min < 2 * Lval r j := hd_spec.1
  have hd_ne : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d_min]? ≠
      ([0, 0] ++ M r (n - 1))[d_min]? := hd_spec.2
  have hd_min_prop : ∀ d < d_min,
      ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d]? = ([0, 0] ++ M r (n - 1))[d]? := by
    intro d hd; by_contra hneq; exact Nat.find_min hex_mis hd ⟨lt_trans hd hd_lt, hneq⟩
  have hd_ge : Lval r j ≤ d_min := by
    by_contra hlt
    apply hd_ne
    rcases M_prefix_le hr (show j ≤ n - 1 by omega) with ⟨rest, hrest⟩
    have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
    have hlt_j : d_min < ([0, 0] ++ M r j).length := by omega
    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
        List.getElem?_append_left hlt_j,
        ← hrest, show [0, 0] ++ (M r j ++ rest) = ([0, 0] ++ M r j) ++ rest by simp [List.append_assoc],
        List.getElem?_append_left hlt_j]
  set e := d_min - Lval r j + 1
  have he1 : 1 ≤ e := by omega
  have hele : e ≤ Lval r j := by omega
  have he_lt_m : e ≤ (M r m').length + 2 := by
    have := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at this
    unfold Lval at this hd_lt hd_ge; omega
  set lcp := (M r m').length + d_min
  have hlcp_lt : lcp < mid.length := by
    rw [hmid_decomp]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have h1 := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at h1
    unfold Lval at h1 hd_lt hd_ge; omega
  have hagree_lcp : mid.take lcp = ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take lcp := by
    apply List.ext_getElem?; intro idx
    by_cases hidx : idx < lcp
    · rw [List.getElem?_take_of_lt hidx, List.getElem?_take_of_lt hidx]
      by_cases h1 : idx < (M r m').length
      · rw [hmid_decomp]
        rw [show (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
              (M r m').map (tau r) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
            show (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] =
              (M r m').map (tau r) ++ ([0, 0] ++ M r (n - 1) ++ [0, 0]) by simp [List.append_assoc],
            List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      · have hL_side : mid[idx]? = ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[idx - (M r m').length]? := by
          rw [hmid_decomp,
              show (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                (M r m').map (tau r) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega), List.length_map]
        have hR_side : ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0])[idx]? =
            ([0, 0] ++ M r (n - 1))[idx - (M r m').length]? := by
          have hlt_n1 : idx - (M r m').length < ([0, 0] ++ M r (n - 1)).length := by
            have h2 := Lval_shift_k_ge_16 hr j
            have h3 := Lval_shift_k_ge_16 hr m'
            rw [show j + (2 * r + 1) = m' by omega] at h2
            rw [show m' + (2 * r + 1) = n - 1 by omega] at h3
            simp; unfold Lval at h2 h3 hd_lt; omega
          rw [show (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] =
                (M r m').map (tau r) ++ (([0, 0] ++ M r (n - 1)) ++ [0, 0]) by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega), List.length_map,
              List.getElem?_append_left hlt_n1]
        rw [hL_side, hR_side]
        exact hd_min_prop (idx - (M r m').length) (by omega)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  let w_e := ([0, 0] ++ (M r m').map (tau r)).take e
  have hwe_len : w_e.length = e := List.length_take_of_le (by simp; omega)
  let c := w_e.reverse ++ M r j ++ w_e
  have hc_len : c.length = 2 * e + (M r j).length := by simp [c, hwe_len]; omega
  have hcenter : ∀ t, lcp < t → t ≤ mid.length →
      let s_len := t - ((M r m').length + 2 + (M r j).length)
      let w := ([0, 0] ++ (M r m').map (tau r)).take s_len
      let u := w.reverse ++ M r j ++ w
      u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
    intro t ht_gt htle
    dsimp only
    set s_len := t - ((M r m').length + 2 + (M r j).length)
    have hs_ge_e : e ≤ s_len := by
      have hLv : Lval r j = (M r j).length + 2 := rfl
      dsimp only [s_len, e, lcp] at ht_gt ⊢; omega
    have hs_le : s_len ≤ (M r m').length + 2 := by
      rw [hmid_decomp] at htle; simp at htle; omega
    let w := ([0, 0] ++ (M r m').map (tau r)).take s_len
    have hw_len : w.length = s_len := List.length_take_of_le (by simp; omega)
    let u := w.reverse ++ M r j ++ w
    have hM_m_pal : IsPal ((M r m').map (tau r)) := by
      unfold IsPal; rw [← List.map_reverse, M_isPal hr m']
    change u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      have hpos := M_length_pos hr j
      simp only [u, List.length_append, List.length_reverse, List.length_nil] at hlen; omega
    · have hpal := isPal_append_reverse w.reverse (M r j) (M_isPal hr j)
      simpa [u, List.append_assoc, List.reverse_reverse] using hpal
    · have htake_mid : mid.take t = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ w := by
        rw [hmid_decomp]
        have hrew : (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
            ((M r m').map (tau r) ++ [0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) := by
          simp [List.append_assoc]
        rw [hrew, List.take_append, List.take_of_length_le (by simp; dsimp only [lcp] at ht_gt; unfold Lval at hd_ge; omega)]
        have hsub : t - ((M r m').map (tau r) ++ [0, 0] ++ M r j).length = s_len := by
          dsimp only [s_len]; congr 1; simp; omega
        rw [hsub]
      rw [htake_mid]
      refine ⟨F r n ++ ((M r m').map (tau r) ++ [0, 0]).take (((M r m').length + 2) - s_len), ?_⟩
      have hrev_w : w.reverse = ((M r m').map (tau r) ++ [0, 0]).drop (((M r m').length + 2) - s_len) := by
        have hrev_eq : ((M r m').map (tau r) ++ [0, 0]).reverse = [0, 0] ++ (M r m').map (tau r) := by
          rw [List.reverse_append, hM_m_pal]; rfl
        have h1 : w.reverse = (((M r m').map (tau r) ++ [0, 0]).reverse.take s_len).reverse := by
          simp [w, hrev_eq]
        rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
        simp [List.length_append]
      dsimp only [u]
      rw [hrev_w]
      simp only [← List.append_assoc]
      rw [List.append_assoc (F r n), List.take_append_drop]
      simp [List.append_assoc]
    · rintro ⟨a, b, hab⟩
      have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [List.dropLast_append_of_ne_nil hne_t] at hab
      have hpref_n1 : (F r n ++ (mid.take t).dropLast) <+: F r (n + 1) := by
        rw [hF_succ]
        have h1 : (mid.take t).dropLast <+: mid :=
          (List.dropLast_prefix _).trans (List.take_prefix _ _)
        rcases h1 with ⟨rest, hrest⟩
        exact ⟨rest ++ (F r n).reverse, by rw [← List.append_assoc, List.append_assoc (F r n), hrest]⟩
      have hw_pref : w_e <+: w := by
        refine ⟨w.drop e, ?_⟩
        have : w.take e = w_e := by simp [w, w_e, List.take_take, min_eq_left hs_ge_e]
        conv_lhs => arg 1; rw [← this]
        exact List.take_append_drop _ _
      rcases hw_pref with ⟨w_rest, hw_rest⟩
      have hlen_wrest : w_rest.length = s_len - e := by
        have := congrArg List.length hw_rest; simp [hwe_len, hw_len] at this; omega
      have hu_c : u = w_rest.reverse ++ c ++ w_rest := by
        simp only [u, c, ← hw_rest, List.reverse_append, List.append_assoc]
      set a0 := a.length + (s_len - e)
      set split_pos := (F r n).length + (M r m').length + 2
      have ha_bound : a.length + s_len ≤ split_pos - 1 := by
        have hlen := congrArg List.length hab
        have hlen_u : u.length = 2 * s_len + (M r j).length := by simp [u, hw_len]; omega
        rw [List.length_append, List.length_append, hlen_u, List.length_append, List.length_dropLast,
            List.length_take_of_le htle] at hlen
        omega
      have hc_eq : (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b) = F r n ++ (mid.take t).dropLast := by
        rw [← hab, hu_c]; simp [List.append_assoc]
      have ha0_len : (a ++ w_rest.reverse).length = a0 := by simp [a0, hlen_wrest]
      have htake_mid_eq : mid.take t = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ w := by
        rw [hmid_decomp]
        have hrew : (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
            ((M r m').map (tau r) ++ [0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) := by
          simp [List.append_assoc]
        rw [hrew, List.take_append, List.take_of_length_le (by simp; dsimp only [lcp] at ht_gt; unfold Lval at hd_ge; omega)]
        have hsub : t - ((M r m').map (tau r) ++ [0, 0] ++ M r j).length = s_len := by simp [s_len]; omega
        rw [hsub]
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [hw_len]; omega)
      have hc_in_split_imp_Fn : a0 + c.length ≤ split_pos → c <:+: F r n := by
        intro hle_sp
        have htake_sp : (F r n ++ (mid.take t).dropLast).take split_pos =
            F r n ++ (M r m').map (tau r) ++ [0, 0] := by
          rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne]
          have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ w.dropLast) =
              (F r n ++ (M r m').map (tau r) ++ [0, 0]) ++ (M r j ++ w.dropLast) := by
            simp [List.append_assoc]
          rw [hrew, show split_pos = (F r n ++ (M r m').map (tau r) ++ [0, 0]).length by
            simp [split_pos, List.length_append]; omega, List.take_left]
        by_cases hle_Fn : a0 + c.length ≤ (F r n).length
        · have h1 := congrArg (List.take (F r n).length) hc_eq
          rw [List.take_left] at h1
          have h2 : ((a ++ w_rest.reverse) ++ c ++ (w_rest ++ b)).take (F r n).length =
              (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b).take ((F r n).length - (a0 + c.length)) := by
            rw [List.take_append, List.take_of_length_le (by simp [ha0_len]; omega),
                List.length_append, ha0_len]
          rw [h2] at h1
          exact ⟨a ++ w_rest.reverse, (w_rest ++ b).take ((F r n).length - (a0 + c.length)), h1⟩
        · have hc_lt_Fn1 : c.length < (F r (n - 1)).length := by
            have h1 := Lval_shift_k_ge_16 hr j
            have h2 := Lval_shift_k_ge_16 hr m'
            rw [show j + (2 * r + 1) = m' by omega] at h1
            rw [show m' + (2 * r + 1) = n - 1 by omega] at h2
            unfold F Lval at *; simp at *; omega
          have hFn_decomp : F r n = F r (n - 1) ++ (M r m').map (tau r) ++ F r (n - 1) := by
            have h1 := M_succ_ge_k (r := r) (n := n - 1) (by omega)
            rw [show n - 1 + 1 = n by omega, show n - 1 - (2 * r + 1) = m' by omega] at h1
            unfold F; rw [h1]; simp [List.append_assoc]
          have hdrop_pre : (F r n ++ (M r m').map (tau r) ++ [0, 0]).drop ((F r n).length - (F r (n - 1)).length) =
              F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] := by
            have hrew : F r n ++ (M r m').map (tau r) ++ [0, 0] =
                (F r (n - 1) ++ (M r m').map (tau r)) ++ (F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0]) := by
              conv_lhs => rw [hFn_decomp]
              simp [List.append_assoc]
            have hlen_pre : (F r (n - 1) ++ (M r m').map (tau r)).length =
                (F r n).length - (F r (n - 1)).length := by
              conv_rhs => rw [hFn_decomp]
              simp [List.length_append]; omega
            rw [hrew, ← hlen_pre, List.drop_left]
          have hc_in_pre : c <:+: F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] := by
            refine ⟨(a ++ w_rest.reverse).drop ((F r n).length - (F r (n - 1)).length),
                (w_rest ++ b).take (split_pos - (a0 + c.length)), ?_⟩
            have h1 := congrArg (fun l => (l.take split_pos).drop ((F r n).length - (F r (n - 1)).length)) hc_eq
            rw [htake_sp, hdrop_pre] at h1
            have h2 : (((a ++ w_rest.reverse) ++ c ++ (w_rest ++ b)).take split_pos).drop
                ((F r n).length - (F r (n - 1)).length) =
                (a ++ w_rest.reverse).drop ((F r n).length - (F r (n - 1)).length) ++ c ++
                  (w_rest ++ b).take (split_pos - (a0 + c.length)) := by
              rw [List.take_append, List.take_of_length_le (by simp [ha0_len]; omega),
                  List.length_append, ha0_len,
                  List.append_assoc, List.drop_append_of_le_length (by omega)]
              simp [List.append_assoc]
            rw [h2] at h1; exact h1
          have hpre_Fn : F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] <+: F r n := by
            rw [hFn_decomp]; refine ⟨M r (n - 1) ++ [0, 0], ?_⟩; unfold F; simp [List.append_assoc]
          exact hc_in_pre.trans hpre_Fn.isInfix
      by_cases hj1 : j < 2 * r - 1
      · have hd_eq : d_min = Lval r j := by
          by_contra hne
          have h := hd_min_prop (Lval r j) (by omega)
          have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
          have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
            rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                  ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
          rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
          have hlt_M : (M r j).length < (M r (j + 1)).length := by
            rw [M_lt_k (by omega), M_lt_k (by omega)]; exact Pext_length_lt_succ hr (by omega)
          have hmem : (M r (j + 1))[(M r j).length]'hlt_M ∈ P r (j + 1) := by
            have hmeq : M r (j + 1) = P r (j + 1) := by rw [M_lt_k (by omega), Pext_lt (by omega)]
            exact hmeq ▸ List.getElem_mem hlt_M
          have hne0 : (M r (j + 1))[(M r j).length]'hlt_M ≠ 0 := by
            have := P_mem_bounds hr (by omega) hmem; omega
          have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some ((M r (j + 1))[(M r j).length]'hlt_M) := by
            rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                show Lval r j - ([0, 0] : List ℕ).length = (M r j).length by unfold Lval; simp,
                List.getElem?_append_left hlt_M, List.getElem?_eq_getElem hlt_M]
          rw [hl, hr'] at h; exact hne0 (Option.some.inj h).symm
        have he_eq : e = 1 := by omega
        have hwe_eq : w_e = [0] := by simp [w_e, he_eq]
        have hc_eq' : c = [0] ++ P r j ++ [0] := by
          simp only [c, hwe_eq, List.reverse_cons, List.reverse_nil, List.nil_append,
              M_lt_k (show j < 2 * r + 1 by omega), Pext_lt (show j < 2 * r by omega)]
        have hP_no0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr (by omega) h; omega
        have hc_le_sp : a0 + c.length ≤ split_pos := by
          by_contra hgt
          have h0_sp1 : (F r n ++ (mid.take t).dropLast)[split_pos - 1]? = some 0 := by
            rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by simp [split_pos]; omega),
                show split_pos - 1 - (F r n).length - ((M r m').map (tau r)).length = 1 by simp [split_pos]; omega]
            rfl
          rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
              ha0_len, List.getElem?_append_left (by omega)] at h0_sp1
          rw [hc_eq'] at h0_sp1
          have hlen_c' : c.length = (P r j).length + 2 := by rw [hc_eq']; simp
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at h0_sp1
          exact hP_no0 (List.mem_of_getElem? h0_sp1)
        exact F_no_0P0 hr hj1 (by rw [← hj_eq, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
      · by_cases hj2 : j = 2 * r - 1
        · have hMj_eq : M r j = R r := by rw [hj2, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
          have hd_eq : d_min = Lval r j + 1 := by
            have hle_d : d_min ≤ Lval r j + 1 := by
              apply Nat.find_min'
              refine ⟨by unfold Lval; have := M_length_pos hr j; omega, ?_⟩
              have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
              have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                      ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                    List.getElem?_append_right (by omega), hlen_j,
                    show Lval r j + 1 - Lval r j = 1 by omega]; rfl
              rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
              have hM_j1 : M r (j + 1) = R r ++ [0] ++ R r := by
                rw [show j + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
              have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 1 := by
                rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                    show Lval r j + 1 - ([0, 0] : List ℕ).length = (R r).length + 1 by unfold Lval; rw [hMj_eq]; simp,
                    List.getElem?_append_left (by rw [hM_j1]; simp; have := R_length_ge_sixteen hr; omega),
                    hM_j1, List.getElem?_append_right (by simp)]
                have hsub : (R r).length + 1 - (R r ++ [0]).length = 0 := by simp
                rw [hsub, List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
              rw [hl, hr']; simp
            have hge_d : Lval r j + 1 ≤ d_min := by
              by_contra hlt
              have heq : d_min = Lval r j := by omega
              apply hd_ne; rw [heq]
              have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
              have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                      ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                    List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
              rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
              have hM_j1 : M r (j + 1) = R r ++ [0] ++ R r := by
                rw [show j + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
              have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                    show Lval r j - ([0, 0] : List ℕ).length = (R r).length by unfold Lval; rw [hMj_eq]; simp,
                    List.getElem?_append_left (by rw [hM_j1]; simp),
                    hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _), Nat.sub_self]
                rfl
              rw [hl, hr']
            omega
          have he_eq : e = 2 := by omega
          have hwe_eq : w_e = [0, 0] := by simp [w_e, he_eq]
          have hc_eq' : c = [0, 0] ++ R r ++ [0, 0] := by simp [c, hwe_eq, hMj_eq]
          have hR_no0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
          have hc_le_sp : a0 + c.length ≤ split_pos := by
            by_contra hgt
            have hlen_c' : c.length = 4 + (R r).length := by rw [hc_eq']; simp; omega
            rcases (show split_pos = a0 + 3 + (R r).length ∨
                (a0 + 2 ≤ split_pos - 1 ∧ split_pos - 1 < a0 + 2 + (R r).length) by omega) with heq_sp | ⟨h1, h2⟩
            · have h1_at : (F r n ++ (mid.take t).dropLast)[split_pos]? = some 1 := by
                rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
                simp only [List.append_assoc]
                rw [List.getElem?_append_right (by simp [split_pos]; omega),
                    show split_pos - (F r n).length - ((M r m').map (tau r)).length = 2 by simp [split_pos]; omega]
                simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
                rw [List.getElem?_append_left (M_length_pos hr j),
                    List.getElem?_eq_getElem (M_length_pos hr j), M_getElem_zero hr j]
              rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
                  ha0_len, List.getElem?_append_left (by omega)] at h1_at
              rw [hc_eq', show split_pos - a0 = 3 + (R r).length by omega,
                  List.getElem?_append_right (by simp; omega)] at h1_at
              have hsub2 : 3 + (R r).length - ([0, 0] ++ R r).length = 1 := by simp; omega
              rw [hsub2] at h1_at; simp at h1_at
            · have h0_at : (F r n ++ (mid.take t).dropLast)[split_pos - 1]? = some 0 := by
                rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
                simp only [List.append_assoc]
                rw [List.getElem?_append_right (by simp [split_pos]; omega),
                    show split_pos - 1 - (F r n).length - ((M r m').map (tau r)).length = 1 by simp [split_pos]; omega]
                rfl
              rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
                  ha0_len, List.getElem?_append_left (by omega)] at h0_at
              rw [hc_eq', List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega)] at h0_at
              exact hR_no0 (List.mem_of_getElem? h0_at)
          exact F_no_00R00 hr (by rw [← hj2, ← hj_eq, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
        · by_cases hj3 : j = 2 * r
          · have hMj_eq : M r j = Ptop r := by rw [hj3, M_lt_k (by omega), Pext_top]
            have hPtop_len_pos : 0 < (Ptop r).length := by
              have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
            have hPtop_first : (Ptop r)[0]'hPtop_len_pos = 1 := by
              have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
            have hd_eq : d_min = Lval r j + 2 := by
              have hle_d : d_min ≤ Lval r j + 2 := by
                apply Nat.find_min'
                refine ⟨by unfold Lval; have := M_length_pos hr j; omega, ?_⟩
                have hlen_j : ([0, 0] ++ M r j ++ [0, 0]).length = Lval r j + 2 := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 2]? = some (r + 1) := by
                  rw [List.getElem?_append_right (by omega), hlen_j, Nat.sub_self,
                      List.getElem?_map, List.getElem?_eq_getElem (M_length_pos hr m'), M_getElem_zero hr m']
                  simp [tau]; split_ifs <;> omega
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                  rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 2]? = some 1 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j + 2 - ([0, 0] : List ℕ).length = (Ptop r).length + 2 by unfold Lval; rw [hMj_eq]; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp; omega),
                      hM_j1, List.getElem?_append_right (by simp)]
                  have hsub : (Ptop r).length + 2 - (Ptop r ++ [0, 0]).length = 0 := by simp
                  rw [hsub, List.getElem?_eq_getElem hPtop_len_pos, hPtop_first]
                rw [hl, hr']; intro h; have := Option.some.inj h; omega
              have hge_d : Lval r j + 2 ≤ d_min := by
                by_contra hlt
                rcases (show d_min = Lval r j ∨ d_min = Lval r j + 1 by omega) with heq | heq
                · apply hd_ne; rw [heq]
                  have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                  have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                        List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
                  rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                  have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                    rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                  have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                    rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                        show Lval r j - ([0, 0] : List ℕ).length = (Ptop r).length by unfold Lval; rw [hMj_eq]; simp,
                        List.getElem?_append_left (by rw [hM_j1]; simp),
                        hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _), Nat.sub_self]
                    rfl
                  rw [hl, hr']
                · apply hd_ne; rw [heq]
                  have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                  have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                        List.getElem?_append_right (by omega), hlen_j,
                        show Lval r j + 1 - Lval r j = 1 by omega]; rfl
                  rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                  have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                    rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                  have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 0 := by
                    rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                        show Lval r j + 1 - ([0, 0] : List ℕ).length = (Ptop r).length + 1 by unfold Lval; rw [hMj_eq]; simp,
                        List.getElem?_append_left (by rw [hM_j1]; simp),
                        hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
                    have hsub : (Ptop r).length + 1 - (Ptop r).length = 1 := by omega
                    rw [hsub]; rfl
                  rw [hl, hr']
              omega
            have he_eq : e = 3 := by omega
            have hwe_eq : w_e = [0, 0, r + 1] := by
              have hfirst_m : ((M r m').map (tau r))[0]'(by simp; exact M_length_pos hr m') = r + 1 := by
                simp [M_getElem_zero hr m', tau]; split_ifs <;> omega
              have hm_cons : (M r m').map (tau r) = (r + 1) :: ((M r m').map (tau r)).drop 1 := by
                have := List.drop_eq_getElem_cons (show 0 < ((M r m').map (tau r)).length by simp; exact M_length_pos hr m')
                simpa [hfirst_m] using this
              simp only [w_e, he_eq]
              conv_lhs => rw [hm_cons]
              rfl
            have hc_eq' : c = [r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1] := by simp [c, hwe_eq, hMj_eq]
            have hFn1_rb : F r (n + 1) = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k + 1) [.A])) ++ [0, 0] := by
              rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k + 1), show 2 * r + 1 + (2 * k + 1) = n + 1 by omega]
            rcases hpref_n1 with ⟨tail_n1, htail_n1⟩
            have hc_n1 : ((a ++ w_rest.reverse) ++ [r + 1]) ++ ([0, 0] ++ Ptop r ++ [0, 0]) ++
                ([r + 1] ++ w_rest ++ b ++ tail_n1) = F r (n + 1) := by
              rw [← htail_n1, ← hc_eq, hc_eq']; simp [List.append_assoc]
            have hrb_one : [0, 0] ++ Ptop r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0] := by
              simp [renderBlocks, blockWord, Pext_top]
            rw [hFn1_rb, hrb_one] at hc_n1
            rcases infix_renderBlocks_parse hr hc_n1 with ⟨idx, hidx_le, hpos_idx, htake_idx⟩
            simp only [List.length_singleton] at htake_idx
            set bs1 := expandWord k hk (sigmaIter k hk (2 * k + 1) [.A])
            have hidx_lt : idx < bs1.length := by
              by_contra hge
              have hle : bs1.length ≤ idx := by omega
              have : (bs1.drop idx).take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
              rw [this] at htake_idx; simp at htake_idx
            have hbs_idx : bs1[idx]'hidx_lt = (false, ⟨2 * r, by omega⟩) := by
              have h1 : (bs1.drop idx).take 1 = [bs1[idx]'hidx_lt] := by
                rw [List.drop_eq_getElem_cons hidx_lt]; rfl
              rw [h1] at htake_idx; exact (List.cons.inj htake_idx).1
            have h00_sp : (renderBlocks r bs1 ++ [0, 0])[split_pos - 2]? = some 0 ∧
                (renderBlocks r bs1 ++ [0, 0])[split_pos - 1]? = some 0 := by
              rw [← hFn1_rb, hF_succ, hmid_decomp]
              have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) ++ (F r n).reverse =
                  (F r n ++ (M r m').map (tau r)) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) ++ (F r n).reverse) := by
                simp [List.append_assoc]
              rw [hrew]
              have hlen_p : (F r n ++ (M r m').map (tau r)).length = split_pos - 2 := by simp [split_pos]
              constructor
              · rw [List.getElem?_append_right (by omega), hlen_p, Nat.sub_self]; rfl
              · rw [List.getElem?_append_right (by omega), hlen_p, show split_pos - 1 - (split_pos - 2) = 1 by omega]; rfl
            rcases (renderBlocks_zero_zero_iff hr bs1 (split_pos - 2)).mp h00_sp with ⟨idx_sp, hidx_sp_le, hpos_sp⟩
            have hpos_idx' : blockPos r bs1 idx = a0 + 1 := by
              have : ((a ++ w_rest.reverse) ++ [r + 1]).length = a0 + 1 := by
                rw [List.length_append, ha0_len]; rfl
              rw [← hpos_idx, this]
            have hidx_lt_sp : idx < idx_sp := by
              by_contra hge
              by_cases heq : idx_sp = idx
              · subst heq; omega
              · have := blockPos_strictMono hr bs1 (t₁ := idx_sp) (t₂ := idx) (by omega) hidx_le; omega
            have hbp_le : blockPos r bs1 (idx + 1) ≤ blockPos r bs1 idx_sp := by
              by_cases heq : idx + 1 = idx_sp
              · rw [heq]
              · exact le_of_lt (blockPos_strictMono hr bs1 (by omega) hidx_sp_le)
            have hbp_succ : blockPos r bs1 (idx + 1) = a0 + 1 + 2 + (Ptop r).length := by
              rw [blockPos_succ r hidx_lt, hpos_idx', hbs_idx]
              unfold blockWord; simp [Pext_top]
            have hc_le_sp : a0 + c.length ≤ split_pos := by
              have hlen_c' : c.length = 6 + (Ptop r).length := by rw [hc_eq']; simp; omega
              by_contra hgt
              have heq_sp : a0 + 5 + (Ptop r).length = split_pos := by omega
              have h1_at : (F r (n + 1))[split_pos]? = some 1 := by
                rw [hF_succ, hmid_decomp]
                have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) ++ (F r n).reverse =
                    (F r n ++ (M r m').map (tau r) ++ [0, 0]) ++ (M r j ++ ([0, 0] ++ (M r m').map (tau r) ++ (F r n).reverse)) := by
                  simp [List.append_assoc]
                rw [hrew, List.getElem?_append_right (by simp [split_pos]; omega)]
                have hsub : split_pos - (F r n ++ (M r m').map (tau r) ++ [0, 0]).length = 0 := by
                  simp [split_pos]; omega
                rw [hsub, List.getElem?_append_left (M_length_pos hr j),
                    List.getElem?_eq_getElem (M_length_pos hr j), M_getElem_zero hr j]
              have hr1_at : (F r (n + 1))[split_pos]? = some (r + 1) := by
                rw [← htail_n1, ← hc_eq, hc_eq']
                rw [show (a ++ w_rest.reverse) ++ ([r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1]) ++ (w_rest ++ b) ++ tail_n1 =
                      (a ++ w_rest.reverse) ++ (([r + 1, 0, 0] ++ Ptop r) ++ ([0, 0, r + 1] ++ (w_rest ++ b ++ tail_n1))) by
                    simp [List.append_assoc],
                    List.getElem?_append_right (by rw [ha0_len]; omega), ha0_len,
                    show split_pos - a0 = 5 + (Ptop r).length by omega,
                    List.getElem?_append_right (by simp; omega)]
                have hsub : 5 + (Ptop r).length - ([r + 1, 0, 0] ++ Ptop r).length = 2 := by simp; omega
                rw [hsub]; rfl
              rw [h1_at] at hr1_at; simp at hr1_at; omega
            have hn_eq_j3 : 2 * (2 * r + 1) + 1 + 2 * r = n := by omega
            exact F_no_r100Ptop00r1 hr (by rw [hn_eq_j3, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
          · have hjk : 2 * r + 1 ≤ j := by omega
            have hge_d : Lval r j + 2 ≤ d_min := by
              by_contra hlt
              rcases (show d_min = Lval r j ∨ d_min = Lval r j + 1 by omega) with heq | heq
              · apply hd_ne; rw [heq]
                have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                  rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                      List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 := M_succ_ge_k (r := r) (n := j) hjk
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j - ([0, 0] : List ℕ).length = (M r j).length by unfold Lval; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp),
                      hM_j1]; simp only [List.append_assoc]
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                rw [hl, hr']
              · apply hd_ne; rw [heq]
                have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                  rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                      List.getElem?_append_right (by omega), hlen_j,
                      show Lval r j + 1 - Lval r j = 1 by omega]; rfl
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 := M_succ_ge_k (r := r) (n := j) hjk
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 0 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j + 1 - ([0, 0] : List ℕ).length = (M r j).length + 1 by unfold Lval; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp),
                      hM_j1]; simp only [List.append_assoc]
                  rw [List.getElem?_append_right (by omega), show (M r j).length + 1 - (M r j).length = 1 by omega]; rfl
                rw [hl, hr']
            rcases hpref_n1 with ⟨tail_n1, htail_n1⟩
            have hc_n1 : (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b ++ tail_n1) =
                F r (2 * (2 * r + 1) + 1 + j + 1) := by
              rw [show 2 * (2 * r + 1) + 1 + j + 1 = n + 1 by omega, ← htail_n1, ← hc_eq]
              simp [List.append_assoc]
            have hm'_r : 2 * r + 1 + j = m' := by omega
            have hn1_r : 2 * (2 * r + 1) + j = n - 1 := by omega
            have hc_n1' : (a ++ w_rest.reverse) ++
                ((([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)).reverse ++
                  M r j ++ ([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)) ++
                (w_rest ++ b ++ tail_n1) = F r (2 * (2 * r + 1) + 1 + j + 1) := by
              rw [hm'_r]; exact hc_n1
            exact F_isRich_step_E_jk hr hjk hd_lt hge_d (by rwa [hm'_r, hn1_r]) hc_n1'
              (by rw [ha0_len, hm'_r, ← hj_eq]; omega)
  have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
    have hc := hcenter mid.length hlcp_lt (le_refl _)
    dsimp only at hc
    have hs_eq : mid.length - ((M r m').length + 2 + (M r j).length) = (M r m').length + 2 := by
      rw [hmid_decomp]; simp; omega
    have hw_eq : ([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length)) =
        [0, 0] ++ (M r m').map (tau r) := by
      rw [hs_eq, List.take_of_length_le (by simp)]
    have hu_eq : (([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length))).reverse ++
        M r j ++ ([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length)) = mid := by
      rw [hw_eq, List.reverse_append]
      have hpal : ((M r m').map (tau r)).reverse = (M r m').map (tau r) := by
        rw [← List.map_reverse, M_isPal hr m']
      rw [hpal, hmid_decomp]; simp [List.append_assoc]
    rw [hu_eq, List.take_length] at hc
    exact hc.2.2.2
  refine ⟨?_, hnot_mid⟩
  rw [isRich_iff_hasUniPalSuffix]
  have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
  intro m hm1 hmle
  by_cases hle0 : m ≤ (F r n).length
  · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
  · set t := m - (F r n).length
    have ht1 : 1 ≤ t := by omega
    have htle : t ≤ mid.length := by
      change m ≤ (F r n ++ mid).length at hmle
      rw [List.length_append] at hmle; omega
    rw [List.take_append, List.take_of_length_le (by omega)]
    by_cases ht_lcp : t ≤ lcp
    · apply F_reflect_suffix hr (by omega) ht1 htle
      have htake_eq : mid.take t = ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take t := by
        calc mid.take t = (mid.take lcp).take t := by rw [List.take_take, min_eq_left ht_lcp]
          _ = (((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take lcp).take t := by rw [hagree_lcp]
          _ = _ := by rw [List.take_take, min_eq_left ht_lcp]
      rw [show (M r (n - (2 * r + 1))).map (tau r) = mid from rfl, htake_eq,
          show n - 1 - (2 * r + 1) = m' by omega]
      have hrev_wing : ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).reverse =
          F r (n - 1) ++ (M r m').map (tau r) := by
        have h1 : (F r (n - 1) ++ (M r m').map (tau r)).reverse =
            (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] := by
          rw [List.reverse_append, F_isPal hr (n - 1), ← List.map_reverse, M_isPal hr m']
          unfold F; simp [List.append_assoc]
        rw [← h1, List.reverse_reverse]
      rcases List.take_prefix t ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]) with ⟨s, hs⟩
      refine ⟨s.reverse, ?_⟩
      have h := congrArg List.reverse hs
      rw [List.reverse_append, hrev_wing] at h
      exact h
    · exact ⟨_, hcenter t (by omega) htle⟩

/-- **Lemma 3 (Core):** `F r n` is rich for EVERY `n : ℕ` (`r ≥ 2`). -/
theorem F_isRich {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsRich (F r n) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  induction n with
  | zero => exact F_isRich_base hr (by omega)
  | succ n ih =>
    by_cases hbase : n + 1 ≤ k
    · exact F_isRich_base hr hbase
    · have hnk : k ≤ n := by omega
      let mid := (M r (n - k)).map (tau r)
      have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by simp [mid]; exact M_length_pos hr (n - k))
      have hmid_pal : IsPal mid := by
        unfold IsPal mid; rw [← List.map_reverse, M_isPal hr (n - k)]
      have hF_succ : F r (n + 1) = F r n ++ mid ++ (F r n).reverse := by
        rw [F_isPal hr n]
        unfold F mid
        rw [M_succ_ge_k hnk]
        simp [k, List.append_assoc]
      rw [hF_succ]
      -- Unified helper: for n ≥ k + 1 and 1 ≤ t ≤ mid.length, if (mid.take t).reverse <:+ F r (n - 1) ++ (M r (n - 1 - k)).map (tau r),
      -- then u = (mid.take t).reverse ++ F r (n - 1) ++ mid.take t is a unioccurrent palindromic suffix of F r n ++ mid.take t!
      have hreflect : ∀ (hn1 : k + 1 ≤ n) (t : ℕ) (ht1 : 1 ≤ t) (htle : t ≤ mid.length)
          (hsuf : (mid.take t).reverse <:+ F r (n - 1) ++ (M r (n - 1 - k)).map (tau r)),
          ∃ u, u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
        intro hn1 t ht1 htle hsuf
        let u := (mid.take t).reverse ++ F r (n - 1) ++ mid.take t
        refine ⟨u, by simp [u, F], ?_, ?_, ?_⟩
        · simpa [u, List.append_assoc, List.reverse_reverse] using
            isPal_append_reverse (mid.take t).reverse (F r (n - 1)) (F_isPal hr (n - 1))
        · rcases hsuf with ⟨pref, hpref⟩
          refine ⟨pref, ?_⟩
          have hFn_eq : F r n = F r (n - 1) ++ (M r (n - 1 - k)).map (tau r) ++ F r (n - 1) := by
            have := M_succ_ge_k (r := r) (n := n - 1) (by omega)
            rw [show n - 1 + 1 = n by omega] at this
            unfold F; rw [this]; simp [k, List.append_assoc]
          rw [hFn_eq, ← hpref]
          simp [u, List.append_assoc]
        · rintro ⟨a, b, hab⟩
          have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          rw [List.dropLast_append_of_ne_nil hne_t] at hab
          have hlen_t : (mid.take t).length = t := List.length_take_of_le htle
          have hlen_ab : a.length + t + (F r (n - 1)).length + t + b.length = (F r n).length + t - 1 := by
            have := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_dropLast] at this
            omega
          have htake_F : (F r n ++ (mid.take t).dropLast).take (F r n).length = F r n := List.take_left
          have h1 := congrArg (List.take (F r n).length) hab
          rw [htake_F] at h1
          have hpre_end : (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (F r n).length := by
            simp only [List.length_append, List.length_reverse, hlen_t]; omega
          have h2 : (a ++ u ++ b).take (F r n).length =
              (a ++ (mid.take t).reverse) ++ F r (n - 1) ++
                (mid.take t ++ b).take ((F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length) := by
            have hrew : a ++ u ++ b = (a ++ (mid.take t).reverse ++ F r (n - 1)) ++ (mid.take t ++ b) := by
              simp [u, List.append_assoc]
            rw [hrew, List.take_append, List.take_of_length_le hpre_end]
          rw [h2] at h1
          rcases F_pred_no_interior_occ hr (by omega) h1 with hpre0 | hsuf0
          · have hlen0 := congrArg List.length hpre0
            simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen0
            omega
          · have hlen_s := congrArg List.length hsuf0
            have hlen_tb : (F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (mid.take t ++ b).length := by
              simp only [List.length_append, List.length_reverse, hlen_t]; omega
            rw [List.length_take_of_le hlen_tb] at hlen_s
            simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen_s
            omega
      -- Helper to close by IsRich.palClosure once we prove (1) IsRich (F r n ++ mid) and (2) ¬ (mid <:+: (F r n ++ mid).dropLast)
      suffices hboth : IsRich (F r n ++ mid) ∧ ¬ (mid <:+: (F r n ++ mid).dropLast) by
        exact hboth.1.palClosure hmid_ne hmid_pal hboth.2
      -- Case split on n:
      -- (A) n = k: mid = [r + 1]
      by_cases hA : n = k
      · have hmid_eq : mid = [r + 1] := by
          simp only [mid, hA, Nat.sub_self, M_lt_k (show 0 < 2 * r + 1 by omega), Pext_lt (show 0 < 2 * r by omega),
              P_zero, List.map_cons, List.map_nil, tau]
          split_ifs <;> simp <;> omega
        have hr1_not : r + 1 ∉ F r n := by
          intro hmem
          rw [hA] at hmem
          unfold F at hmem
          rw [M_eq_k] at hmem
          unfold Ptop2 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Nat.succ_ne_zero, false_or] at hmem
          rcases hmem with h | h <;> (have := Ptop_mem_lt hr h; omega)
        have hnot : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
          rw [hmid_eq, List.dropLast_concat]
          intro hinf; exact hr1_not (singleton_infix_iff.mp hinf)
        refine ⟨?_, hnot⟩
        rw [hmid_eq]
        exact ih.append_singleton [r + 1] (by simp) rfl ⟨F r n, by simp⟩
          (fun hinf => hr1_not (singleton_infix_iff.mp hinf))
      · -- Now n ≥ k + 1!
        have hn1 : k + 1 ≤ n := by omega
        -- (B) k + 1 ≤ n ≤ 2 * k - 2 (i.e. 1 ≤ n - k ≤ 2 * r - 1): mid = (P r j).map (tau r)
        by_cases hB : n - k < 2 * r
        · set j := n - k
          have hj1 : 1 ≤ j := by omega
          have hmid_P : mid = (P r j).map (tau r) := by
            show (M r j).map (tau r) = (P r j).map (tau r)
            rw [M_lt_k (show j < 2 * r + 1 by omega), Pext_lt hB]
          have hmid_rich : IsRich mid := by
            rw [hmid_P]
            exact ((B_R_isRich hr).2.of_infix (P_prefix_R hr hB).isInfix).map (tau_injective r)
          have hmid_gt_r : ∀ c ∈ mid, r < c := by
            intro c hc
            rw [hmid_P, List.mem_map] at hc
            rcases hc with ⟨a, ha, rfl⟩
            have hb := P_mem_bounds hr hB ha
            unfold tau; split_ifs <;> omega
          have hprev_mid : (M r (n - 1 - k)).map (tau r) = (P r (j - 1)).map (tau r) := by
            rw [show n - 1 - k = j - 1 by omega, M_lt_k (by omega), Pext_lt (by omega)]
          have hprev_pref : (P r (j - 1)).map (tau r) <+: mid := by
            rw [hmid_P]
            rcases P_prefix_le hr (show j - 1 ≤ j by omega) hB with ⟨s, hs⟩
            exact ⟨s.map (tau r), by rw [← List.map_append, hs]⟩
          -- Every Q-block in F r n has index < j, so is a prefix of (P r (j - 1)).map (tau r)!
          have hFn_Q_sub : ∀ u, u ≠ [] → (∀ c ∈ u, r < c) → u <:+: F r n →
              u <:+: (P r (j - 1)).map (tau r) := by
            intro u hu_ne hgt hu_inf
            have hno0 : 0 ∉ u := fun h => by have := hgt 0 h; omega
            have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk j [.A])) ++ [0, 0] := by
              rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r j, show k + j = n by omega]
            rw [hFn_rb] at hu_inf
            rcases zero_free_infix_renderBlocks hr hu_ne hno0 hu_inf with ⟨b, hb_mem, hu_b⟩
            -- b must have b.1 = true (otherwise blockWord r b has letters ≤ r!)
            have hb1 : b.1 = true := by
              cases h1 : b.1 with
              | true => rfl
              | false =>
                exfalso
                obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil u hu_ne
                have hc_b : c ∈ blockWord r b := hu_b.subset hc
                unfold blockWord at hc_b
                simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc_b
                have := Pext_mem_lt hr hc_b
                have := hgt c hc
                omega
            -- Since b ∈ expandWord (sigmaIter j [.A]), it comes from some x ∈ sigmaIter j [.A]!
            unfold expandWord at hb_mem
            rw [List.mem_flatMap] at hb_mem
            rcases hb_mem with ⟨x, hx_mem, hb_x⟩
            have hbounds := sigmaIter_A_mem_bounds k hk j
            cases x with
            | A => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
            | alpha i => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
            | B => exact absurd (hbounds.2.1 hx_mem) (by omega)
            | beta i =>
              have hi_lt : i.val < j := hbounds.1 i hx_mem
              simp [expandSym] at hb_x
              rw [hb_x] at hu_b
              have hbw : blockWord r (true, i) = (P r i.val).map (tau r) := by
                unfold blockWord; simp [Pext_lt (show i.val < 2 * r by omega)]
              rw [hbw] at hu_b
              rcases P_prefix_le hr (show i.val ≤ j - 1 by omega) (by omega) with ⟨s, hs⟩
              exact hu_b.trans ⟨[], s.map (tau r), by rw [List.nil_append, ← List.map_append, hs]⟩
          have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
            intro hinf
            rw [List.dropLast_append_of_ne_nil hmid_ne] at hinf
            -- mid is 0-free, and F r n ends in [0, 0], so mid <:+: F r n ∨ mid <:+: mid.dropLast!
            rcases hinf with ⟨a, b, hab⟩
            by_cases ha_le : a.length + mid.length ≤ (F r n).length
            · have hmid_Fn : mid <:+: F r n := by
                have h1 := congrArg (List.take (F r n).length) hab
                rw [List.take_left] at h1
                have h2 : (a ++ mid ++ b).take (F r n).length =
                    a ++ mid ++ b.take ((F r n).length - (a.length + mid.length)) := by
                  rw [List.take_append, List.take_of_length_le (by simp; omega)]
                  simp [List.length_append]
                rw [h2] at h1
                exact ⟨a, b.take ((F r n).length - (a.length + mid.length)), h1⟩
              have hsub := hFn_Q_sub mid hmid_ne hmid_gt_r hmid_Fn
              have hle := hsub.length_le
              rw [hmid_P, List.length_map, List.length_map] at hle
              have hlt := P_length_lt_succ hr (show (j - 1) + 1 < 2 * r by omega)
              rw [show j - 1 + 1 = j by omega] at hlt
              omega
            · by_cases ha_ge : (F r n).length ≤ a.length
              · have hlen := congrArg List.length hab
                simp only [List.length_append, List.length_dropLast] at hlen
                have := List.length_pos_iff_ne_nil.mpr hmid_ne
                omega
              · -- Crosses boundary: index (F r n).length - 1 is 0 and lies inside mid!
                have h0_mem : 0 ∈ mid := by
                  have hget := congrArg (fun l => l[(F r n).length - 1]?) hab
                  have hFn_last : (F r n ++ mid.dropLast)[(F r n).length - 1]? = some 0 := by
                    rw [List.getElem?_append_left (by unfold F; simp)]
                    unfold F; rw [List.getElem?_append_right (by simp)]
                    have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                    rw [this]; rfl
                  rw [hFn_last, List.append_assoc, List.getElem?_append_right (by omega),
                      List.getElem?_append_left (by omega)] at hget
                  exact List.mem_of_getElem? hget
                have := hmid_gt_r 0 h0_mem; omega
          refine ⟨?_, hnot_mid⟩
          rw [isRich_iff_hasUniPalSuffix]
          have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
          intro m hm1 hmle
          by_cases hle0 : m ≤ (F r n).length
          · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
          · set t := m - (F r n).length
            have ht1 : 1 ≤ t := by omega
            have htle : t ≤ mid.length := by simp at hmle; omega
            rw [List.take_append, List.take_of_length_le (by omega)]
            by_cases ht_lcp : t ≤ (P r (j - 1)).length
            · apply hreflect hn1 t ht1 htle
              have htake_eq : mid.take t = ((P r (j - 1)).map (tau r)).take t := by
                rcases hprev_pref with ⟨s, hs⟩
                rw [← hs, List.take_append_of_le_length (by simp; omega)]
              rw [htake_eq, hprev_mid]
              have hpal_prev : IsPal ((P r (j - 1)).map (tau r)) := by
                unfold IsPal; rw [← List.map_reverse, P_isPal hr (by omega)]
              have hsuf1 : (((P r (j - 1)).map (tau r)).take t).reverse <:+ (P r (j - 1)).map (tau r) := by
                rcases List.take_prefix t ((P r (j - 1)).map (tau r)) with ⟨s, hs⟩
                refine ⟨s.reverse, ?_⟩
                have h := congrArg List.reverse hs
                rw [List.reverse_append, hpal_prev] at h; exact h
              rcases hsuf1 with ⟨s, hs⟩
              exact ⟨F r (n - 1) ++ s, by rw [List.append_assoc, hs]⟩
            · -- t > |P r (j - 1)|: take unioccurrent pal suffix u of mid.take t!
              rcases (isRich_iff_hasUniPalSuffix _).mp hmid_rich t ht1 htle with
                ⟨u, hu_ne, hu_pal, hu_suf, hu_uni⟩
              refine ⟨u, hu_ne, hu_pal, ?_, ?_⟩
              · rcases hu_suf with ⟨s, hs⟩
                exact ⟨F r n ++ s, by rw [List.append_assoc, hs]⟩
              · have hu_gt : ∀ c ∈ u, r < c := fun c hc => hmid_gt_r c (List.mem_of_mem_take (hu_suf.subset hc))
                have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                rw [List.dropLast_append_of_ne_nil hne_t]
                rintro ⟨a, b, hab⟩
                by_cases ha_le : a.length + u.length ≤ (F r n).length
                · have hu_Fn : u <:+: F r n := by
                    have h1 := congrArg (List.take (F r n).length) hab
                    rw [List.take_left] at h1
                    have h2 : (a ++ u ++ b).take (F r n).length =
                        a ++ u ++ b.take ((F r n).length - (a.length + u.length)) := by
                      rw [List.take_append, List.take_of_length_le (by simp; omega)]
                      simp [List.length_append]
                    rw [h2] at h1
                    exact ⟨a, b.take ((F r n).length - (a.length + u.length)), h1⟩
                  have hu_prev : u <:+: (P r (j - 1)).map (tau r) := hFn_Q_sub u hu_ne hu_gt hu_Fn
                  have hprev_in_dl : (P r (j - 1)).map (tau r) <+: (mid.take t).dropLast := by
                    rcases hprev_pref with ⟨s, hs⟩
                    refine ⟨((mid.take t).dropLast).drop ((P r (j - 1)).map (tau r)).length, ?_⟩
                    have htake_prev : ((mid.take t).dropLast).take ((P r (j - 1)).map (tau r)).length =
                        (P r (j - 1)).map (tau r) := by
                      rw [List.dropLast_eq_take, List.take_take, min_eq_left (by simp [htle]; omega),
                          List.take_take, min_eq_left (by simp; omega), ← hs, List.take_left]
                    conv_lhs => arg 1; rw [← htake_prev]
                    exact List.take_append_drop _ _
                  exact hu_uni (hu_prev.trans hprev_in_dl.isInfix)
                · by_cases ha_ge : (F r n).length ≤ a.length
                  · apply hu_uni
                    refine ⟨a.drop (F r n).length, b, ?_⟩
                    have h1 := congrArg (List.drop (F r n).length) hab
                    rw [List.drop_left] at h1
                    have h2 : (a ++ u ++ b).drop (F r n).length = a.drop (F r n).length ++ u ++ b := by
                      rw [List.append_assoc, List.drop_append_of_le_length ha_ge, List.append_assoc]
                    rw [h2] at h1; exact h1
                  · have h0_mem : 0 ∈ u := by
                      have hget := congrArg (fun l => l[(F r n).length - 1]?) hab
                      have hFn_last : (F r n ++ (mid.take t).dropLast)[(F r n).length - 1]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                        rw [this]; rfl
                      rw [hFn_last, List.append_assoc, List.getElem?_append_right (by omega),
                          List.getElem?_append_left (by omega)] at hget
                      exact List.mem_of_getElem? hget
                    have := hu_gt 0 h0_mem; omega
        · -- (C) n - k = 2 * r (i.e. n = 2*k - 1): mid = τ(R r) ++ [0] ++ τ(R r)
          by_cases hC : n - k = 2 * r
          · have hn_eq : n = 2 * k - 1 := by omega
            have hmid_eq : mid = (R r).map (tau r) ++ [0] ++ (R r).map (tau r) := by
              simp only [mid, hC, M_lt_k (show 2 * r < 2 * r + 1 by omega), Pext_top, Ptop,
                  List.map_append, List.map_cons, List.map_nil, tau_zero]
            have hprev_eq : (M r (n - 1 - k)).map (tau r) = (R r).map (tau r) := by
              rw [show n - 1 - k = 2 * r - 1 by omega, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
            have hR_no0 : 0 ∉ (R r).map (tau r) := by
              intro h; rw [List.mem_map] at h
              rcases h with ⟨a, ha, h0⟩
              have hb := R_mem_bounds hr ha
              unfold tau at h0; split_ifs at h0 <;> omega
            have hR_pal : IsPal ((R r).map (tau r)) := by
              unfold IsPal; rw [← List.map_reverse, R_isPal hr]
            have hR_first : ((R r).map (tau r))[0]'(by simp; have := R_length_ge_sixteen hr; omega) = r + 1 := by
              simp [R_getElem_zero hr, tau]; split_ifs <;> omega
            -- [r + 1, 0, r + 1] does NOT occur in F r (2k - 1)!
            have hno_r10r1 : ¬ ([r + 1, 0, r + 1] <:+: F r n) := by
              intro hinf
              have hno00 : ¬ ([0, 0] <:+: ([r + 1, 0, r + 1] : List ℕ)) := by
                rintro ⟨s, t, hst⟩
                have hlen := congrArg List.length hst
                simp at hlen
                rcases (show s.length = 0 ∨ s.length = 1 by omega) with hs0 | hs1
                · have hs : s = [] := List.eq_nil_of_length_eq_zero hs0
                  subst hs; simp at hst
                · rcases List.length_eq_one_iff.mp hs1 with ⟨x, rfl⟩
                  simp at hst
              have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * r) [.A])) ++ [0, 0] := by
                rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * r), show k + 2 * r = n by omega]
              rw [hFn_rb] at hinf
              rcases factor_no_zero_zero_in_block hr hinf hno00 with hle1 | ⟨b, hb_mem, hsub⟩
              · simp at hle1
              · -- [r+1, 0, r+1] <:+: [0] ++ blockWord r b ++ [0] implies [r+1, 0, r+1] <:+: blockWord r b!
                have hsub_bw : [r + 1, 0, r + 1] <:+: blockWord r b := by
                  rcases hsub with ⟨s, t, hst⟩
                  have hs1 : 1 ≤ s.length := by
                    by_contra h0; have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst hs; simp at hst
                  have ht1 : 1 ≤ t.length := by
                    by_contra h0; have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst ht
                    have hget := congrArg (fun l => l[l.length - 1]?) hst
                    simp only [List.append_nil] at hget
                    have hl : (s ++ [r + 1, 0, r + 1])[(s ++ [r + 1, 0, r + 1]).length - 1]? = some (r + 1) := by
                      rw [List.getElem?_append_right (by simp)]
                      have : (s ++ [r + 1, 0, r + 1]).length - 1 - s.length = 2 := by simp
                      rw [this]; rfl
                    have hr' : ([0] ++ blockWord r b ++ [0])[([0] ++ blockWord r b ++ [0]).length - 1]? = some 0 := by
                      rw [List.getElem?_append_right (by simp)]
                      have : ([0] ++ blockWord r b ++ [0]).length - 1 - ([0] ++ blockWord r b).length = 0 := by simp
                      rw [this]; rfl
                    rw [hl, hr'] at hget; simp at hget
                  refine ⟨s.drop 1, t.dropLast, ?_⟩
                  have h1 := congrArg (fun l => (l.drop 1).dropLast) hst
                  have hdrop1 : (s ++ [r + 1, 0, r + 1] ++ t).drop 1 = s.drop 1 ++ [r + 1, 0, r + 1] ++ t := by
                    rw [List.append_assoc, List.drop_append_of_le_length hs1, List.append_assoc]
                  have hdl : (s.drop 1 ++ [r + 1, 0, r + 1] ++ t).dropLast =
                      s.drop 1 ++ [r + 1, 0, r + 1] ++ t.dropLast :=
                    List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))
                  have hrhs : (([0] ++ blockWord r b ++ [0]).drop 1).dropLast = blockWord r b := by
                    simp [List.dropLast_concat]
                  rw [hdrop1, hdl, hrhs] at h1; exact h1
                have hr1_in : r + 1 ∈ blockWord r b := hsub_bw.subset (by simp)
                have h0_in : 0 ∈ blockWord r b := hsub_bw.subset (by simp)
                unfold expandWord at hb_mem
                rw [List.mem_flatMap] at hb_mem
                rcases hb_mem with ⟨x, hx_mem, hb_x⟩
                have hbounds := sigmaIter_A_mem_bounds k hk (2 * r)
                cases x with
                | A =>
                  simp [expandSym] at hb_x; rw [hb_x] at hr1_in
                  unfold blockWord at hr1_in; simp at hr1_in
                  have := Pext_mem_lt hr hr1_in; omega
                | alpha i =>
                  simp [expandSym] at hb_x; rw [hb_x] at hr1_in
                  unfold blockWord at hr1_in; simp at hr1_in
                  have := Pext_mem_lt hr hr1_in; omega
                | B => exact absurd (hbounds.2.1 hx_mem) (by omega)
                | beta i =>
                  have hi_lt : i.val < 2 * r := hbounds.1 i hx_mem
                  simp [expandSym] at hb_x; rw [hb_x] at h0_in
                  unfold blockWord at h0_in; simp [Pext_lt hi_lt] at h0_in
                  rcases h0_in with ⟨a, ha, h0⟩
                  have hb := P_mem_bounds hr hi_lt ha
                  unfold tau at h0; split_ifs at h0 <;> omega
            -- Unified center-palindrome helper for (R r).length + 1 < t ≤ mid.length:
            have hcenter : ∀ t, (R r).length + 1 < t → t ≤ mid.length →
                let e := t - ((R r).length + 1)
                let u := (((R r).map (tau r)).take e).reverse ++ [0] ++ ((R r).map (tau r)).take e
                u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
              intro t ht_gt htle
              set e := t - ((R r).length + 1)
              have he1 : 1 ≤ e := by omega
              have hele : e ≤ (R r).length := by rw [hmid_eq] at htle; simp at htle; omega
              let u := (((R r).map (tau r)).take e).reverse ++ [0] ++ ((R r).map (tau r)).take e
              refine ⟨by simp [u], ?_, ?_, ?_⟩
              · simpa [u, List.append_assoc, List.reverse_reverse] using
                  isPal_append_reverse (((R r).map (tau r)).take e).reverse [0] rfl
              · have htake_mid : mid.take t = (R r).map (tau r) ++ [0] ++ ((R r).map (tau r)).take e := by
                  rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                  simp [e, List.length_append]
                rw [htake_mid]
                refine ⟨F r n ++ ((R r).map (tau r)).take ((R r).length - e), ?_⟩
                have hrev : (((R r).map (tau r)).take e).reverse = ((R r).map (tau r)).drop ((R r).length - e) := by
                  have h1 : (((R r).map (tau r)).take e).reverse =
                      (((R r).map (tau r)).reverse.take e).reverse := by rw [hR_pal]
                  rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse, List.length_map]
                simp only [u, hrev, ← List.append_assoc]
                rw [List.append_assoc (F r n), List.take_append_drop]
              · rintro ⟨a, b, hab⟩
                have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                rw [List.dropLast_append_of_ne_nil hne_t] at hab
                have htake_dl : (mid.take t).dropLast = (R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast := by
                  have htake_mid : mid.take t = (R r).map (tau r) ++ [0] ++ ((R r).map (tau r)).take e := by
                    rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                    simp [e, List.length_append]
                  rw [htake_mid, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]
                rw [htake_dl] at hab
                -- Look at the [r+1, 0, r+1] centered at index a.length + e in u!
                have hlen_te : (((R r).map (tau r)).take e).length = e := by simp [hele]
                have hr10r1_at : ∀ off, off < 3 →
                    (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[a.length + e - 1 + off]? =
                      ([r + 1, 0, r + 1] : List ℕ)[off]? := by
                  intro off hoff
                  rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                      show a.length + e - 1 + off - a.length = e - 1 + off by omega,
                      List.getElem?_append_left (by simp [u, hlen_te]; omega)]
                  rcases (show off = 0 ∨ off = 1 ∨ off = 2 by omega) with rfl | rfl | rfl
                  · rw [Nat.add_zero, List.append_assoc, List.getElem?_append_left (by simp [hlen_te]; omega),
                        List.getElem?_eq_getElem (by simp [hlen_te]; omega), List.getElem_reverse]
                    simp [hlen_te, hR_first]
                  · rw [show e - 1 + 1 = e by omega, List.append_assoc,
                        List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te, Nat.sub_self]
                    rfl
                  · rw [show e - 1 + 2 = e + 1 by omega, List.append_assoc,
                        List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                        show e + 1 - e = 1 by omega]
                    change (((R r).map (tau r)).take e)[0]? = some (r + 1)
                    rw [List.getElem?_take_of_lt (by omega),
                        List.getElem?_eq_getElem (by simp; have := R_length_ge_sixteen hr; omega), hR_first]
                -- Position a.length + e has value 0 and both neighbors are r + 1!
                have h0_pos := hr10r1_at 1 (by omega)
                rw [show a.length + e - 1 + 1 = a.length + e by omega] at h0_pos
                have hpos_ge : (F r n).length ≤ a.length + e - 1 := by
                  by_contra hlt
                  by_cases hle : a.length + e + 2 ≤ (F r n).length
                  · apply hno_r10r1
                    refine ⟨(F r n).take (a.length + e - 1), (F r n).drop (a.length + e - 1 + 3), ?_⟩
                    have h3 : ((F r n).drop (a.length + e - 1)).take 3 = [r + 1, 0, r + 1] := by
                      apply List.ext_getElem?; intro j
                      by_cases hj3 : j < 3
                      · rw [List.getElem?_take_of_lt hj3, List.getElem?_drop]
                        have h' := hr10r1_at j hj3
                        rw [List.getElem?_append_left (by omega)] at h'; exact h'
                      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                    calc _ = (F r n).take (a.length + e - 1) ++ ((F r n).drop (a.length + e - 1)).take 3 ++ _ := by rw [h3]
                      _ = (F r n).take (a.length + e - 1 + 3) ++ _ := by rw [List.take_add]
                      _ = F r n := List.take_append_drop _ _
                  · -- Crosses boundary: a.length + e - 1 < |F r n| and a.length + e + 1 ≥ |F r n|
                    -- Since F r n ends in [0, 0] (indices |F r n| - 2 and |F r n| - 1 are BOTH 0!),
                    -- neither (a.length + e - 1) nor (a.length + e + 1) can be r + 1!
                    have hFn_last1 : (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[(F r n).length - 1]? = some 0 := by
                      rw [List.getElem?_append_left (by unfold F; simp)]
                      unfold F; rw [List.getElem?_append_right (by simp)]
                      have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                      rw [this]; rfl
                    have hFn_last2 : (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[(F r n).length - 2]? = some 0 := by
                      rw [List.getElem?_append_left (by unfold F; simp)]
                      unfold F; rw [List.getElem?_append_right (by simp)]
                      have : ([0, 0] ++ M r n ++ [0, 0]).length - 2 - ([0, 0] ++ M r n).length = 0 := by simp
                      rw [this]; rfl
                    rcases (show a.length + e - 1 = (F r n).length - 1 ∨
                        a.length + e - 1 = (F r n).length - 2 by omega) with heq1 | heq2
                    · have h := hr10r1_at 0 (by omega); rw [Nat.add_zero, heq1, hFn_last1] at h; simp at h
                    · have h := hr10r1_at 0 (by omega); rw [Nat.add_zero, heq2, hFn_last2] at h; simp at h
                -- Now a.length + e ≥ (F r n).length + 1, so index a.length + e lies in ((R r).map (tau r) ++ [0] ++ ...)!
                -- Its ONLY 0 is at offset (R r).length!
                rw [List.getElem?_append_right (by omega)] at h0_pos
                have hoff_eq : a.length + e - (F r n).length = (R r).length := by
                  by_contra hne_off
                  rcases lt_or_gt_of_ne hne_off with hlt | hgt
                  · rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega)] at h0_pos
                    exact hR_no0 (List.mem_of_getElem? h0_pos)
                  · rw [List.getElem?_append_right (by simp; omega)] at h0_pos
                    exact hR_no0 (List.mem_of_mem_take (List.mem_of_mem_dropLast (List.mem_of_getElem? h0_pos)))
                have hlen := congrArg List.length hab
                simp only [u, List.length_append, List.length_reverse, hlen_te, List.length_cons,
                    List.length_nil, List.length_dropLast, List.length_map] at hlen
                omega
            have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
              have hc := hcenter mid.length (by rw [hmid_eq]; simp; have := R_length_ge_sixteen hr; omega) (le_refl _)
              dsimp only at hc
              have hu_eq : ((((R r).map (tau r)).take (mid.length - ((R r).length + 1))).reverse ++ [0] ++
                  ((R r).map (tau r)).take (mid.length - ((R r).length + 1))) = mid := by
                rw [hmid_eq]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                rw [show (R r).length + 1 + (R r).length - ((R r).length + 1) = (R r).length by omega]
                have htk : ((R r).map (tau r)).take (R r).length = (R r).map (tau r) := by
                  rw [List.take_of_length_le (by simp)]
                rw [htk, hR_pal]
              rw [hu_eq, List.take_length] at hc
              exact hc.2.2.2
            refine ⟨?_, hnot_mid⟩
            rw [isRich_iff_hasUniPalSuffix]
            have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
            intro m hm1 hmle
            by_cases hle0 : m ≤ (F r n).length
            · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
            · set t := m - (F r n).length
              have ht1 : 1 ≤ t := by omega
              have htle : t ≤ mid.length := by simp at hmle; omega
              rw [List.take_append, List.take_of_length_le (by omega)]
              by_cases ht_lcp : t ≤ (R r).length + 1
              · apply hreflect hn1 t ht1 htle
                have htake_sub : mid.take t = ((R r).map (tau r) ++ [0]).take t := by
                  rw [hmid_eq, List.take_append_of_le_length (by simp; omega)]
                rw [htake_sub, hprev_eq]
                have hsuf1 : (((R r).map (tau r) ++ [0]).take t).reverse <:+ [0] ++ (R r).map (tau r) := by
                  have hrev_eq : ((R r).map (tau r) ++ [0]).reverse = [0] ++ (R r).map (tau r) := by
                    rw [List.reverse_append, hR_pal]; rfl
                  rcases List.take_prefix t ((R r).map (tau r) ++ [0]) with ⟨s, hs⟩
                  refine ⟨s.reverse, ?_⟩
                  have h := congrArg List.reverse hs
                  rw [List.reverse_append, hrev_eq] at h
                  exact h
                rcases hsuf1 with ⟨s, hs⟩
                have hF_ends0 : F r (n - 1) = ([0, 0] ++ M r (n - 1) ++ [0]) ++ [0] := by
                  unfold F; simp [List.append_assoc]
                refine ⟨([0, 0] ++ M r (n - 1) ++ [0]) ++ s, ?_⟩
                rw [hF_ends0]
                have : ([0, 0] ++ M r (n - 1) ++ [0]) ++ (s ++ (((R r).map (tau r) ++ [0]).take t).reverse) =
                    ([0, 0] ++ M r (n - 1) ++ [0]) ++ ([0] ++ (R r).map (tau r)) := by rw [hs]
                simpa [List.append_assoc] using this
              · exact ⟨_, hcenter t (by omega) htle⟩
          · -- (D) n - k = 2 * r + 1 = k (i.e. n = 2*k): mid = Q_{k-1} ++ [0, 0] ++ Q_{k-1}
            by_cases hD : n - k = k
            · have hmid_eq : mid = (Ptop r).map (tau r) ++ [0, 0] ++ (Ptop r).map (tau r) := by
                show (M r (n - k)).map (tau r) = _
                rw [hD, show k = 2 * r + 1 by rfl, M_eq_k]
                simp [Ptop2, List.map_append, tau_zero]
              have hprev_eq : (M r (n - 1 - k)).map (tau r) = (Ptop r).map (tau r) := by
                rw [show n - 1 - k = 2 * r by omega, M_lt_k (by omega), Pext_top]
              have hQ_pal : IsPal ((Ptop r).map (tau r)) := by
                unfold IsPal; rw [← List.map_reverse, Ptop_isPal hr]
              have hQ_no00 : ¬ ([0, 0] <:+: (Ptop r).map (tau r)) := by
                rintro ⟨s, t, hst⟩
                have h1 := congrArg (List.map (tau r)) hst
                simp only [List.map_append, List.map_cons, List.map_nil, tau_zero, map_tau_invol] at h1
                have := Pext_no_zero_zero (j := 2 * r) hr; rw [Pext_top] at this
                exact this ⟨s.map (tau r), t.map (tau r), h1⟩
              have hQ_len_pos : 0 < ((Ptop r).map (tau r)).length := by
                simp; have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
              have hQ_first : ((Ptop r).map (tau r))[0]'hQ_len_pos = r + 1 := by
                have h0 : (Ptop r)[0]'(by simpa using hQ_len_pos) = 1 := by
                  have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
                simp [h0, tau]; split_ifs <;> omega
              -- [r + 1, 0, 0, r + 1] does NOT occur in F r (2*k)!
              have hno_r100r1 : ¬ ([r + 1, 0, 0, r + 1] <:+: F r n) := by
                rintro ⟨s, t, hst⟩
                have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk k [.A])) ++ [0, 0] := by
                  rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r k, show k + k = n by omega]
                rw [hFn_rb] at hst
                set bs := expandWord k hk (sigmaIter k hk k [.A])
                have h00_at : (renderBlocks r bs ++ [0, 0])[s.length + 1]? = some 0 ∧
                    (renderBlocks r bs ++ [0, 0])[s.length + 2]? = some 0 := by
                  constructor
                  · rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                        show s.length + 1 - s.length = 1 by omega]; rfl
                  · rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                        show s.length + 2 - s.length = 2 by omega]; rfl
                rcases (renderBlocks_zero_zero_iff hr bs (s.length + 1)).mp h00_at with ⟨idx, hidx_le, hpos⟩
                -- Neither idx = 0 (needs s.length + 1 = 0) nor idx = bs.length (needs letter after [0, 0])!
                have hidx_pos : 0 < idx := by
                  by_contra h0; have : idx = 0 := by omega
                  rw [this, blockPos_zero] at hpos; omega
                have hidx_lt : idx < bs.length := by
                  by_contra hge
                  have heq : idx = bs.length := by omega
                  rw [heq, blockPos_last] at hpos
                  have hlen := congrArg List.length hst
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                  omega
                -- Both bs[idx - 1] and bs[idx] must have .1 = true (since letter before is r + 1 and letter after is r + 1)!
                have hnext_eq : (renderBlocks r bs ++ [0, 0])[s.length + 3]? = some (r + 1) := by
                  rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                      show s.length + 3 - s.length = 3 by omega]; rfl
                have hprev_eq : (renderBlocks r bs ++ [0, 0])[s.length]? = some (r + 1) := by
                  rw [← hst, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                have hb_next : (bs[idx]'hidx_lt).1 = true := by
                  have hget : (renderBlocks r bs ++ [0, 0])[blockPos r bs idx + 2]? =
                      some ((blockWord r (bs[idx]'hidx_lt))[0]'(blockWord_length_pos hr _)) := by
                    have hsp : renderBlocks r bs = renderBlocks r (bs.take idx) ++
                        ([0, 0] ++ blockWord r (bs[idx]'hidx_lt)) ++ renderBlocks r (bs.drop (idx + 1)) := by
                      have h1 : bs = bs.take idx ++ [bs[idx]'hidx_lt] ++ bs.drop (idx + 1) := by
                        rw [← List.take_succ_eq_append_getElem hidx_lt, List.take_append_drop]
                      conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                      simp [List.append_assoc]
                    rw [hsp]
                    simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by unfold blockPos; omega)]
                    have hsub : blockPos r bs idx + 2 - (renderBlocks r (bs.take idx)).length = 2 := by
                      unfold blockPos; omega
                    rw [hsub]
                    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    rw [List.getElem?_append_left (blockWord_length_pos hr _), List.getElem?_eq_getElem]
                  rw [show s.length + 3 = blockPos r bs idx + 2 by omega, hget, blockWord_getElem_zero hr] at hnext_eq
                  cases h1 : (bs[idx]'hidx_lt).1 with
                  | true => rfl
                  | false => simp [h1] at hnext_eq; omega
                have hb_prev : (bs[idx - 1]'(by omega)).1 = true := by
                  have hlt1 : idx - 1 < bs.length := by omega
                  have hget : (renderBlocks r bs ++ [0, 0])[blockPos r bs idx - 1]? =
                      some ((blockWord r (bs[idx - 1]'hlt1))[(blockWord r (bs[idx - 1]'hlt1)).length - 1]'(by
                        have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega)) := by
                    have hsp : renderBlocks r bs = renderBlocks r (bs.take (idx - 1)) ++
                        ([0, 0] ++ blockWord r (bs[idx - 1]'hlt1)) ++ renderBlocks r (bs.drop idx) := by
                      have h1 : bs = bs.take (idx - 1) ++ [bs[idx - 1]'hlt1] ++ bs.drop idx := by
                        have h := List.take_append_drop ((idx - 1) + 1) bs
                        rw [List.take_succ_eq_append_getElem hlt1, show idx - 1 + 1 = idx by omega] at h
                        exact h.symm
                      conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                      simp [List.append_assoc]
                    have hbp_succ : blockPos r bs idx = (renderBlocks r (bs.take (idx - 1))).length + 2 + (blockWord r (bs[idx - 1]'hlt1)).length := by
                      have h := blockPos_succ r hlt1
                      rw [show idx - 1 + 1 = idx by omega] at h; unfold blockPos at h; exact h
                    rw [hsp]; simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega)]
                    have hsub : blockPos r bs idx - 1 - (renderBlocks r (bs.take (idx - 1))).length =
                        2 + ((blockWord r (bs[idx - 1]'hlt1)).length - 1) := by
                      have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega
                    rw [hsub]
                    simp only [List.cons_append, List.nil_append]
                    have hstep2 : ∀ (l : List ℕ) (a b : ℕ) (m : ℕ), (a :: b :: l)[2 + m]? = l[m]? := by
                      intro l a b m; rw [Nat.add_comm]; rfl
                    rw [hstep2, List.getElem?_append_left (by have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega),
                        List.getElem?_eq_getElem]
                  rw [show s.length = blockPos r bs idx - 1 by omega, hget] at hprev_eq
                  have hlast_eq : (blockWord r (bs[idx - 1]'hlt1))[(blockWord r (bs[idx - 1]'hlt1)).length - 1]'(by
                      have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega) =
                      (blockWord r (bs[idx - 1]'hlt1))[0]'(blockWord_length_pos hr _) := by
                    apply getElem_of_getElem?_eq_some
                    have hpal_b : IsPal (blockWord r (bs[idx - 1]'hlt1)) := by
                      unfold blockWord; split_ifs
                      · unfold IsPal; rw [← List.map_reverse, Pext_isPal hr]
                      · exact Pext_isPal hr
                    have hsym := pal_getElem?_symm hpal_b (blockWord_length_pos hr (bs[idx - 1]'hlt1))
                    simp only [Nat.sub_zero] at hsym
                    rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr _)]
                  rw [hlast_eq, blockWord_getElem_zero hr] at hprev_eq
                  cases h1 : (bs[idx - 1]'hlt1).1 with
                  | true => rfl
                  | false => simp [h1] at hprev_eq; omega
                -- Impossible: in expandWord (Z k), B ∉ Z k, and every beta is flanked by A (false)!
                set zk := sigmaIter k hk k [.A]
                have hbs_eq : bs = expandWord k hk zk := rfl
                have hzk_valid : ValidZ k hk zk := validZ_sigmaIter k (validZ_A k hk)
                have hnoB : Sym.B ∉ zk := fun h => by
                  have := (sigmaIter_A_mem_bounds k hk k).2.1 h; omega
                rcases expandWord_locate zk (show idx - 1 < (expandWord k hk zk).length by rw [← hbs_eq]; omega) with
                  ⟨p, hp, d, hd, hpos_p, hg_p⟩
                rw [← hbs_eq, List.getElem?_eq_getElem (by omega)] at hg_p
                have heq_p := Option.some.inj hg_p
                cases hzp : zk[p]'hp with
                | A =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
                  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> (rw [heq_p] at hb_prev; simp at hb_prev)
                | alpha i =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
                  have hd0 : d = 0 := by omega
                  subst hd0; rw [heq_p] at hb_prev; simp at hb_prev
                | B => exact hnoB (hzp ▸ List.getElem_mem hp)
                | beta i =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
                  have hd0 : d = 0 := by omega
                  subst hd0
                  have hfl := (hzk_valid.beta_flank p i (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
                  have hp1 : p + 1 < zk.length := by
                    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
                  have hzp1 : zk[p + 1]'hp1 = .A := getElem_of_getElem?_eq_some hp1 hfl
                  have hidx_pos' : idx = (expandWord k hk (zk.take (p + 1))).length + 0 := by
                    rw [List.take_succ_eq_append_getElem hp, expandWord_append, List.length_append]
                    have hlen1 : (expandWord k hk [zk[p]'hp]).length = 1 := by
                      simp [expandWord, hzp, expandSym]
                    rw [hlen1]; omega
                  have hg_next : (expandWord k hk zk)[(expandWord k hk (zk.take (p + 1))).length + 0]? =
                      some ((expandSym k hk (zk[p + 1]'hp1))[0]'(by rw [hzp1]; simp [expandSym])) :=
                    flatMap_getElem?_at (expandSym k hk) zk hp1 (d := 0) (by rw [hzp1]; simp [expandSym])
                  rw [← hidx_pos', ← hbs_eq, List.getElem?_eq_getElem hidx_lt] at hg_next
                  have heq_n := Option.some.inj hg_next
                  rw [heq_n] at hb_next
                  simp [hzp1, expandSym] at hb_next
              have hcenter : ∀ t, (Ptop r).length + 2 < t → t ≤ mid.length →
                  let e := t - ((Ptop r).length + 2)
                  let u := (((Ptop r).map (tau r)).take e).reverse ++ [0, 0] ++ ((Ptop r).map (tau r)).take e
                  u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
                intro t ht_gt htle
                set e := t - ((Ptop r).length + 2)
                have he1 : 1 ≤ e := by omega
                have hele : e ≤ (Ptop r).length := by rw [hmid_eq] at htle; simp at htle; omega
                let u := (((Ptop r).map (tau r)).take e).reverse ++ [0, 0] ++ ((Ptop r).map (tau r)).take e
                refine ⟨by simp [u], ?_, ?_, ?_⟩
                · simpa [u, List.append_assoc, List.reverse_reverse] using
                    isPal_append_reverse (((Ptop r).map (tau r)).take e).reverse [0, 0] rfl
                · have htake_mid : mid.take t = (Ptop r).map (tau r) ++ [0, 0] ++ ((Ptop r).map (tau r)).take e := by
                    rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                    simp [e, List.length_append]
                  rw [htake_mid]
                  refine ⟨F r n ++ ((Ptop r).map (tau r)).take ((Ptop r).length - e), ?_⟩
                  have hrev : (((Ptop r).map (tau r)).take e).reverse = ((Ptop r).map (tau r)).drop ((Ptop r).length - e) := by
                    have h1 : (((Ptop r).map (tau r)).take e).reverse =
                        (((Ptop r).map (tau r)).reverse.take e).reverse := by rw [hQ_pal]
                    rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse, List.length_map]
                  simp only [u, hrev, ← List.append_assoc]
                  rw [List.append_assoc (F r n), List.take_append_drop]
                · rintro ⟨a, b, hab⟩
                  have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                  rw [List.dropLast_append_of_ne_nil hne_t] at hab
                  have htake_dl : (mid.take t).dropLast = (Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast := by
                    have htake_mid : mid.take t = (Ptop r).map (tau r) ++ [0, 0] ++ ((Ptop r).map (tau r)).take e := by
                      rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                      simp [e, List.length_append]
                    rw [htake_mid, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]
                  rw [htake_dl] at hab
                  have hlen_te : (((Ptop r).map (tau r)).take e).length = e := by simp [hele]
                  have hr100r1_at : ∀ off, off < 4 →
                      (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[a.length + e - 1 + off]? =
                        ([r + 1, 0, 0, r + 1] : List ℕ)[off]? := by
                    intro off hoff
                    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                        show a.length + e - 1 + off - a.length = e - 1 + off by omega,
                        List.getElem?_append_left (by simp [u, hlen_te]; omega)]
                    rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 by omega) with rfl | rfl | rfl | rfl
                    · rw [Nat.add_zero, List.append_assoc, List.getElem?_append_left (by simp [hlen_te]; omega),
                          List.getElem?_eq_getElem (by simp [hlen_te]; omega), List.getElem_reverse]
                      simp [hlen_te, hQ_first]
                    · rw [show e - 1 + 1 = e by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te, Nat.sub_self]
                      rfl
                    · rw [show e - 1 + 2 = e + 1 by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                          show e + 1 - e = 1 by omega]
                      rfl
                    · rw [show e - 1 + 3 = e + 2 by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                          show e + 2 - e = 2 by omega]
                      change (((Ptop r).map (tau r)).take e)[0]? = some (r + 1)
                      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hQ_len_pos, hQ_first]
                  have hpos_ge : (F r n).length ≤ a.length + e - 1 := by
                    by_contra hlt
                    by_cases hle : a.length + e + 3 ≤ (F r n).length
                    · apply hno_r100r1
                      refine ⟨(F r n).take (a.length + e - 1), (F r n).drop (a.length + e - 1 + 4), ?_⟩
                      have h4 : ((F r n).drop (a.length + e - 1)).take 4 = [r + 1, 0, 0, r + 1] := by
                        apply List.ext_getElem?; intro j
                        by_cases hj4 : j < 4
                        · rw [List.getElem?_take_of_lt hj4, List.getElem?_drop]
                          have h' := hr100r1_at j hj4
                          rw [List.getElem?_append_left (by omega)] at h'; exact h'
                        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                      calc _ = (F r n).take (a.length + e - 1) ++ ((F r n).drop (a.length + e - 1)).take 4 ++ _ := by rw [h4]
                        _ = (F r n).take (a.length + e - 1 + 4) ++ _ := by rw [List.take_add]
                        _ = F r n := List.take_append_drop _ _
                    · -- Crosses boundary of F r n: indices |F r n| - 3, -2, -1 are 1, 0, 0!
                      have hFn_1 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 1]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                        rw [this]; rfl
                      have hFn_2 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 2]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 2 - ([0, 0] ++ M r n).length = 0 := by simp
                        rw [this]; rfl
                      have hFn_3 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 3]? = some 1 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F
                        rw [List.getElem?_append_left (by simp),
                            List.getElem?_append_right (by simp; have := M_length_pos hr n; omega)]
                        have hsub : ([0, 0] ++ M r n ++ [0, 0]).length - 3 - ([0, 0] : List ℕ).length = (M r n).length - 1 := by
                          simp
                        rw [hsub, List.getElem?_eq_getElem (by have := M_length_pos hr n; omega), M_getElem_last hr n]
                      rcases (show a.length + e - 1 = (F r n).length - 1 ∨
                          a.length + e - 1 = (F r n).length - 2 ∨
                          a.length + e - 1 = (F r n).length - 3 by omega) with heq1 | heq2 | heq3
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq1, hFn_1] at h; simp at h
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq2, hFn_2] at h; simp at h
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq3, hFn_3] at h; simp at h; omega
                  -- So [r+1, 0, 0, r+1] starts inside (Ptop r).map (tau r) ++ [0, 0] ++ ...!
                  -- Its [0, 0] at a.length + e MUST be the unique [0, 0] at offset (Ptop r).length!
                  have h00_0 := hr100r1_at 1 (by omega)
                  have h00_1 := hr100r1_at 2 (by omega)
                  rw [show a.length + e - 1 + 1 = a.length + e by omega, List.getElem?_append_right (by omega)] at h00_0
                  rw [show a.length + e - 1 + 2 = a.length + e + 1 by omega, List.getElem?_append_right (by omega)] at h00_1
                  have hoff_eq : a.length + e - (F r n).length = (Ptop r).length := by
                    by_contra hne_off
                    rcases lt_or_gt_of_ne hne_off with hlt | hgt
                    · by_cases hlt1 : a.length + e - (F r n).length + 1 < (Ptop r).length
                      · apply hQ_no00
                        set off := a.length + e - (F r n).length
                        have hp0 : ((Ptop r).map (tau r))[off]? = some 0 := by
                          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_0
                          exact h00_0
                        have hp1 : ((Ptop r).map (tau r))[off + 1]? = some 0 := by
                          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_1
                          simpa [show a.length + e + 1 - (F r n).length = off + 1 by omega] using h00_1
                        refine ⟨((Ptop r).map (tau r)).take off, ((Ptop r).map (tau r)).drop (off + 2), ?_⟩
                        have h2 : (((Ptop r).map (tau r)).drop off).take 2 = [0, 0] := by
                          apply List.ext_getElem?; intro j
                          rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                          · simpa [List.getElem?_take, List.getElem?_drop] using hp0
                          · simpa [List.getElem?_take, List.getElem?_drop] using hp1
                          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                        calc _ = _ ++ (((Ptop r).map (tau r)).drop off).take 2 ++ _ := by rw [h2]
                          _ = ((Ptop r).map (tau r)).take (off + 2) ++ _ := by rw [List.take_add]
                          _ = _ := List.take_append_drop _ _
                      · -- off = (Ptop r).length - 1: last letter of (Ptop r).map (tau r) is r + 1 ≠ 0!
                        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_0
                        have hsym := pal_getElem?_symm hQ_pal hQ_len_pos
                        simp only [Nat.sub_zero, List.length_map] at hsym
                        rw [show a.length + e - (F r n).length = (Ptop r).length - 1 by omega, ← hsym,
                            List.getElem?_eq_getElem hQ_len_pos, hQ_first] at h00_0
                        simp at h00_0
                    · by_cases heq1 : a.length + e - (F r n).length = (Ptop r).length + 1
                      · -- Next letter at off + 1 is first letter of (((Ptop r).map (tau r)).take e).dropLast = r + 1 ≠ 0!
                        rw [List.getElem?_append_right (by simp; omega)] at h00_1
                        have hsub : a.length + e + 1 - (F r n).length - ((Ptop r).map (tau r) ++ [0, 0]).length = 0 := by
                          simp; omega
                        rw [hsub] at h00_1
                        have hlt_dl : 0 < ((((Ptop r).map (tau r)).take e).dropLast).length := by
                          by_contra h0; rw [List.getElem?_eq_none (by omega)] at h00_1; simp at h00_1
                        rw [List.getElem?_eq_getElem hlt_dl, List.getElem_dropLast hlt_dl, List.getElem_take, hQ_first] at h00_1
                        simp at h00_1
                      · -- [0, 0] inside (((Ptop r).map (tau r)).take e).dropLast, impossible by hQ_no00!
                        apply hQ_no00
                        set off := a.length + e - (F r n).length - ((Ptop r).length + 2)
                        have hp0 : ((((Ptop r).map (tau r)).take e).dropLast)[off]? = some 0 := by
                          rw [List.getElem?_append_right (by simp; omega)] at h00_0
                          simpa [off, List.length_append] using h00_0
                        have hp1 : ((((Ptop r).map (tau r)).take e).dropLast)[off + 1]? = some 0 := by
                          rw [List.getElem?_append_right (by simp; omega)] at h00_1
                          simpa [off, List.length_append, show a.length + e + 1 - (F r n).length - ((Ptop r).length + 2) = off + 1 by omega] using h00_1
                        have hinf_dl : [0, 0] <:+: (((Ptop r).map (tau r)).take e).dropLast := by
                          refine ⟨((((Ptop r).map (tau r)).take e).dropLast).take off,
                              ((((Ptop r).map (tau r)).take e).dropLast).drop (off + 2), ?_⟩
                          have h2 : (((((Ptop r).map (tau r)).take e).dropLast).drop off).take 2 = [0, 0] := by
                            apply List.ext_getElem?; intro j
                            rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                            · simpa [List.getElem?_take, List.getElem?_drop] using hp0
                            · simpa [List.getElem?_take, List.getElem?_drop] using hp1
                            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                          calc _ = _ ++ (((((Ptop r).map (tau r)).take e).dropLast).drop off).take 2 ++ _ := by rw [h2]
                            _ = ((((Ptop r).map (tau r)).take e).dropLast).take (off + 2) ++ _ := by rw [List.take_add]
                            _ = _ := List.take_append_drop _ _
                        exact hinf_dl.trans ((List.dropLast_prefix _).trans (List.take_prefix _ _)).isInfix
                  have hlen := congrArg List.length hab
                  simp only [u, List.length_append, List.length_reverse, hlen_te, List.length_cons,
                      List.length_nil, List.length_dropLast, List.length_map] at hlen
                  omega
              have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
                have hc := hcenter mid.length (by rw [hmid_eq]; simp; have := hQ_len_pos; simp at this; omega) (le_refl _)
                dsimp only at hc
                have hu_eq : ((((Ptop r).map (tau r)).take (mid.length - ((Ptop r).length + 2))).reverse ++ [0, 0] ++
                    ((Ptop r).map (tau r)).take (mid.length - ((Ptop r).length + 2))) = mid := by
                  rw [hmid_eq]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                  rw [show (Ptop r).length + 2 + (Ptop r).length - ((Ptop r).length + 2) = (Ptop r).length by omega]
                  have htk : ((Ptop r).map (tau r)).take (Ptop r).length = (Ptop r).map (tau r) := by
                    rw [List.take_of_length_le (by simp)]
                  rw [htk, hQ_pal]
                rw [hu_eq, List.take_length] at hc
                exact hc.2.2.2
              refine ⟨?_, hnot_mid⟩
              rw [isRich_iff_hasUniPalSuffix]
              have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
              intro m hm1 hmle
              by_cases hle0 : m ≤ (F r n).length
              · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
              · set t := m - (F r n).length
                have ht1 : 1 ≤ t := by omega
                have htle : t ≤ mid.length := by simp at hmle; omega
                rw [List.take_append, List.take_of_length_le (by omega)]
                by_cases ht_lcp : t ≤ (Ptop r).length + 2
                · apply hreflect hn1 t ht1 htle
                  have htake_sub : mid.take t = ((Ptop r).map (tau r) ++ [0, 0]).take t := by
                    rw [hmid_eq, List.take_append_of_le_length (by simp; omega)]
                  rw [htake_sub, hprev_eq]
                  have hsuf1 : (((Ptop r).map (tau r) ++ [0, 0]).take t).reverse <:+ [0, 0] ++ (Ptop r).map (tau r) := by
                    have hrev_eq : ((Ptop r).map (tau r) ++ [0, 0]).reverse = [0, 0] ++ (Ptop r).map (tau r) := by
                      rw [List.reverse_append, hQ_pal]; rfl
                    rcases List.take_prefix t ((Ptop r).map (tau r) ++ [0, 0]) with ⟨s, hs⟩
                    refine ⟨s.reverse, ?_⟩
                    have h := congrArg List.reverse hs
                    rw [List.reverse_append, hrev_eq] at h
                    exact h
                  rcases hsuf1 with ⟨s, hs⟩
                  refine ⟨([0, 0] ++ M r (n - 1)) ++ s, ?_⟩
                  have : ([0, 0] ++ M r (n - 1)) ++ (s ++ (((Ptop r).map (tau r) ++ [0, 0]).take t).reverse) =
                      ([0, 0] ++ M r (n - 1)) ++ ([0, 0] ++ (Ptop r).map (tau r)) := by rw [hs]
                  simpa [F, List.append_assoc] using this
                · exact ⟨_, hcenter t (by omega) htle⟩
            · exact F_isRich_step_E hr (by omega) ih

/-- **Lemma 3 (Main):** For every `r ≥ 2`, the infinite `(2r + 1)`-ary word `w_odd r` is rich! -/
theorem w_odd_isInfRich {r : ℕ} (hr : 2 ≤ r) : IsInfRich (w_odd r) := by
  intro i m
  exact (F_isRich hr (2 * r + 1 + (i + m))).of_infix (factor_w_odd_infix_F hr i m)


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


/-! ### Lemma 4: Wing-Mismatch Overlap Bound, Case 2B, and Main Theorem -/

lemma Lval_mono {r : ℕ} (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) : Lval r a ≤ Lval r b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    refine ih.trans ?_
    by_cases h1 : m < 2 * r
    · unfold Lval; rw [M_lt_k (by omega), M_lt_k (by omega)]
      have := Pext_length_lt_succ hr h1; omega
    · by_cases h2 : m = 2 * r
      · subst h2; rw [Lval_top hr, Lval_k]; omega
      · rw [Lval_succ_ge_k (by omega)]; omega

lemma two_mul_Lval_le_of_lt {r n m : ℕ} (hr : 2 ≤ r) (hm : m < 2 * r + 1 + n) :
    2 * Lval r m ≤ Lval r (2 * r + 1 + n) := by
  by_cases h1 : m ≤ 2 * r
  · have hle := Lval_mono hr h1
    have htop := Lval_top hr
    have hk := Lval_k r
    have hge := Lval_mono hr (show 2 * r + 1 ≤ 2 * r + 1 + n by omega)
    omega
  · have hstep := Lval_succ_ge_k (r := r) (n := m) (by omega)
    have hge := Lval_mono hr (show m + 1 ≤ 2 * r + 1 + n by omega)
    omega

lemma piWord_sigmaIter_beta_fin (r n : ℕ) (i : Fin (2 * r + 1)) :
    piWord r (sigmaIter (2 * r + 1) (by omega) n [.beta i]) = [0, 0] ++ (M r (n + i.val)).map (tau r) := by
  have h1 : sigmaIter (2 * r + 1) (by omega) i.val [.beta ⟨0, by omega⟩] = [.beta i] :=
    sigmaIter_beta0_lt (2 * r + 1) (by omega) i.isLt
  rw [← h1, ← sigmaIter_add]
  exact (piWord_sigmaIter_A_and_beta0 r (n + i.val)).2

lemma piWord_sigmaIter_alpha_fin (r n : ℕ) (i : Fin (2 * r + 1)) :
    piWord r (sigmaIter (2 * r + 1) (by omega) n [.alpha i]) = [0, 0] ++ M r (n + i.val) := by
  have h1 : sigmaIter (2 * r + 1) (by omega) n [.alpha i] =
      (sigmaIter (2 * r + 1) (by omega) n [.beta i]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rw [h1, piWord_map_flip, piWord_sigmaIter_beta_fin]
  simp [tau_zero, List.map_map, Function.comp_def, tau_invol]

lemma piWord_sigmaIter_B_eq (r n : ℕ) :
    piWord r (sigmaIter (2 * r + 1) (by omega) n [.B]) = [0, 0] ++ (M r (2 * r + 1 + n)).map (tau r) := by
  have h1 : sigmaIter (2 * r + 1) (by omega) n [.B] =
      (sigmaIter (2 * r + 1) (by omega) n [.A]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rw [h1, piWord_map_flip, (piWord_sigmaIter_A_and_beta0 r n).1]
  simp [tau_zero]

lemma wing_mismatch_ge_two {r n a b d : ℕ}
    (hne : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[d]? ≠ ([0, 0] ++ M r a)[d]?) :
    2 ≤ d := by
  by_contra hlt
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> exact hne rfl

lemma reverse_slice_getElem? {W S : List ℕ} {idx d : ℕ}
    (hS_le : S.length ≤ idx + 2)
    (hslice : (W.drop (idx + 2 - S.length)).take S.length = S)
    (hd : d < S.length) :
    W[idx + 1 - d]? = S.reverse[d]? := by
  have h1 := congrArg (fun l => l[S.length - 1 - d]?) hslice
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show idx + 2 - S.length + (S.length - 1 - d) = idx + 1 - d by omega] at h1
  rw [h1, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_reverse]

/-- Helper: every symbolic square in `z = sigmaIter k hk T [.A]` has `π_d`-period `≥ Lval r (2 * k)`. -/
lemma symbolic_square_period_ge {r T i₀ q_z : ℕ} (hr : 2 ≤ r) (hq1 : 1 ≤ q_z)
    (hbound : i₀ + 2 * q_z ≤ (sigmaIter (2 * r + 1) (by omega) T [.A]).length)
    (hsq : ((sigmaIter (2 * r + 1) (by omega) T [.A]).drop i₀).take q_z =
           ((sigmaIter (2 * r + 1) (by omega) T [.A]).drop (i₀ + q_z)).take q_z) :
    Lval r (2 * (2 * r + 1)) ≤
      (piWord r (((sigmaIter (2 * r + 1) (by omega) T [.A]).drop i₀).take q_z)).length := by
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  rcases sigma_square_structure k hk2 T i₀ q_z hq1 hbound hsq with
    ⟨n, hn, s_flip, W₀, s_start, hW_pre, _, hqz_len, he_le, hbM_B, hs1, hs2, _, _, hpS_lt, hi₀_lt⟩
  set z_base := if s_flip then (sigmaIter k hk1 (T - n) [.A]).map flipSym else sigmaIter k hk1 (T - n) [.A]
  set z_f := sigmaIter k hk1 n z_base
  have hzf_eq : z_f = if s_flip then z.map flipSym else z := by
    dsimp only [z_f, z_base, z]; cases s_flip
    · simp [← sigmaIter_add, show n + (T - n) = T by omega]
    · simp [sigmaIter_map_flip, ← sigmaIter_add, show n + (T - n) = T by omega]
  set b_M := s_start + W₀.length
  set e_end := b_M + 1 + W₀.length
  set p_S := (sigmaIter k hk1 n (z_base.take s_start)).length
  have hzb_sp : z_base = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by
    have h1 : z_base.take b_M = z_base.take s_start ++ W₀ := by rw [← hs1, ← List.take_add]
    have hbM_lt : b_M < z_base.length := by omega
    have h2 : z_base.take e_end = z_base.take b_M ++ [.B] ++ W₀ := by
      calc z_base.take e_end = z_base.take (b_M + 1) ++ (z_base.drop (b_M + 1)).take W₀.length := List.take_add
        _ = z_base.take b_M ++ [.B] ++ W₀ := by rw [hs2, List.take_succ_eq_append_getElem hbM_lt, getElem_of_getElem?_eq_some hbM_lt hbM_B]
    calc z_base = z_base.take e_end ++ z_base.drop e_end := (List.take_append_drop _ _).symm
      _ = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by rw [h2, h1]
  have hzf_sp : z_f = sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
      sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) := by
    dsimp only [z_f]; conv_lhs => rw [hzb_sp]; simp only [sigmaIter_append]
  have hqz_sum : q_z = (sigmaIter k hk1 n W₀).length + (sigmaIter k hk1 n [.B]).length := by
    rw [hqz_len]
    have : sigmaIter k hk1 n (.B :: W₀) = sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ := by
      rw [← sigmaIter_append]; rfl
    rw [this, List.length_append]; omega
  have hp_rot : (piWord r ((z.drop i₀).take q_z)).length =
      (piWord r (sigmaIter k hk1 n W₀)).length + (piWord r (sigmaIter k hk1 n [.B])).length := by
    have hp1 : (piWord r ((z.drop i₀).take q_z)).length = (piWord r ((z_f.drop i₀).take q_z)).length := by
      rw [hzf_eq]; cases s_flip
      · rfl
      · simp only [↓reduceIte, ← List.map_drop, ← List.map_take, piWord_map_flip, List.length_map]
    have hp2 : (piWord r ((z_f.drop p_S).take q_z)).length =
        (piWord r (sigmaIter k hk1 n W₀)).length + (piWord r (sigmaIter k hk1 n [.B])).length := by
      have hslice : (z_f.drop p_S).take q_z = sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B] := by
        rw [hzf_sp]
        have hrew : sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
            sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) =
            sigmaIter k hk1 n (z_base.take s_start) ++
            ((sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B]) ++
              (sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end))) := by simp [List.append_assoc]
        rw [hrew, List.drop_left]
        have : (sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B]).length = q_z := by simp [hqz_sum]
        rw [← this, List.take_left]
      rw [hslice, piWord_append, List.length_append]
    rw [hp1, ← hp2]
    apply flatMap_length_of_periodic_shift (piBlock r) (z := z_f)
    · rw [hzf_eq]; cases s_flip <;> simp <;> omega
    · rw [hzf_sp]; simp only [List.length_append]; omega
    · intro j hj1 hj2
      by_cases hja : i₀ ≤ j
      · have hsq_j : z[j]? = z[j + q_z]? := by
          have := congrArg (fun l => l[j - i₀]?) hsq
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop,
              show i₀ + (j - i₀) = j by omega,
              show i₀ + q_z + (j - i₀) = j + q_z by omega] at this
          exact this
        rw [hzf_eq]; cases s_flip
        · exact hsq_j
        · simp only [↓reduceIte, List.getElem?_map, hsq_j]
      · set uW := sigmaIter k hk1 n W₀
        set uB := sigmaIter k hk1 n [.B]
        have hqz_wb : q_z = uW.length + uB.length := hqz_sum
        have hg1 : z_f[j]? = uW[j - p_S]? := by
          rw [hzf_sp]; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
        have hg2 : z_f[j + q_z]? = uW[j - p_S]? := by
          rw [hzf_sp]
          have hrew : sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB ++ uW ++
              sigmaIter k hk1 n (z_base.drop e_end) =
              (sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB) ++
              (uW ++ sigmaIter k hk1 n (z_base.drop e_end)) := by simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp only [List.length_append]; change p_S + uW.length + uB.length ≤ j + q_z; omega)]
          have hsub : j + q_z - (sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB).length = j - p_S := by
            simp only [List.length_append]; change j + q_z - (p_S + uW.length + uB.length) = j - p_S; omega
          rw [hsub, List.getElem?_append_left (by omega)]
        rw [hg1, hg2]
  rcases hW_pre with ⟨rest, hrest⟩
  have hLW : Lval r (2 * k + n) ≤ (piWord r (sigmaIter k hk1 n W₀)).length := by
    rw [← hrest, sigmaIter_append, ← sigmaIter_add, piWord_append, List.length_append,
        piWord_sigmaIter_A_length, show 2 * r + 1 + (n + k) = 2 * k + n by omega]; omega
  have hmonoL := Lval_mono hr (show 2 * k ≤ 2 * k + n by omega)
  change Lval r (2 * k) ≤ (piWord r ((z.drop i₀).take q_z)).length
  rw [hp_rot]; omega

/-- `sigmaIter` preserves the empty list. -/
lemma sigmaIter_nil (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : sigmaIter k hk n [] = [] := by
  induction n with
  | zero => rfl
  | succ m ihm => change sigmaList k hk (sigmaIter k hk m []) = []; rw [ihm]; rfl

/-- Left wing-mismatch bound helper for `symbolic_square_overlap_bound`. -/
lemma symbolic_square_left_bound {r T i₀ q_z p n a L s_start : ℕ} (hr : 2 ≤ r)
    (s_flip : Bool) (W₀ : List (Sym (2 * r + 1)))
    (z_base z_f : List (Sym (2 * r + 1))) (F_f : List ℕ)
    (hLF : LeftFlankOK (2 * r + 1) (by omega) z_base s_start)
    (hzf_split : z_f = sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start) ++
      sigmaIter (2 * r + 1) (by omega) n W₀ ++
      sigmaIter (2 * r + 1) (by omega) n [.B] ++
      sigmaIter (2 * r + 1) (by omega) n W₀ ++
      sigmaIter (2 * r + 1) (by omega) n (z_base.drop (s_start + W₀.length + 1 + W₀.length)))
    (hFf_def : F_f = piWord r z_f ++ [0, 0])
    (hp_eq : p = (piWord r (((sigmaIter (2 * r + 1) (by omega) T [.A]).drop i₀).take q_z)).length)
    (hp_eq_sum : p = (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length + Lval r (2 * r + 1 + n))
    (hPS_lt_iq : (piWord r (sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start))).length <
      (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take (i₀ + q_z))).length)
    (hi₀_lt_PM : (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length <
      (piWord r (sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start))).length +
      (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length)
    (ha_le : a ≤ (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length)
    (hb_le : (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take (i₀ + q_z))).length ≤ a + L)
    (hW_pre_pi : [0, 0] ++ M r (2 * (2 * r + 1) + n) <+: piWord r (sigmaIter (2 * r + 1) (by omega) n W₀))
    (hW_suf_pi : [0, 0] ++ M r (2 * (2 * r + 1) + n) <:+ piWord r (sigmaIter (2 * r + 1) (by omega) n W₀))
    (hF_f_per : ∀ x, a ≤ x → x + p < a + L → F_f[x]? = F_f[x + p]?)
    (hF_f_sq : ∀ x, (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length ≤ x →
      x < (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take (i₀ + q_z))).length →
      F_f[x]? = F_f[x + p]?) :
    (piWord r (sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start))).length ≤
      a + Lval r (2 * r + 1 + n) + 2 * Lval r n := by
  let k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set L_W := (piWord r (sigmaIter k hk1 n W₀)).length
  set L_B := Lval r (k + n)
  set P_S := (piWord r (sigmaIter k hk1 n (z_base.take s_start))).length
  set P_M := P_S + L_W
  set e_end := s_start + W₀.length + 1 + W₀.length
  change LeftFlankOK k hk1 z_base s_start at hLF
  change z_f = sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
      sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) at hzf_split
  change p = (piWord r ((z.drop i₀).take q_z)).length at hp_eq
  change p = L_W + L_B at hp_eq_sum
  change P_S < (piWord r (z.take (i₀ + q_z))).length at hPS_lt_iq
  change (piWord r (z.take i₀)).length < P_M at hi₀_lt_PM
  change a ≤ (piWord r (z.take i₀)).length at ha_le
  change (piWord r (z.take (i₀ + q_z))).length ≤ a + L at hb_le
  change [0, 0] ++ M r (2 * k + n) <+: piWord r (sigmaIter k hk1 n W₀) at hW_pre_pi
  change [0, 0] ++ M r (2 * k + n) <:+ piWord r (sigmaIter k hk1 n W₀) at hW_suf_pi
  change ∀ x, (piWord r (z.take i₀)).length ≤ x → x < (piWord r (z.take (i₀ + q_z))).length →
      F_f[x]? = F_f[x + p]? at hF_f_sq
  have hsnil : sigmaIter k hk1 n [] = [] := sigmaIter_nil k hk1 n
  have hLW_ge : Lval r (2 * k + n) ≤ L_W := by
    rcases hW_pre_pi with ⟨rest, hrest⟩
    have := congrArg List.length hrest
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    unfold Lval; omega
  rcases hLF with hs0 | ⟨hs3, hB3, hal2, hB1⟩ | ⟨i_fin, hs2, hA2, hbe1⟩
  · subst hs0; simp only [P_S, List.take_zero, hsnil, piWord, List.flatMap_nil, List.length_nil]; exact Nat.zero_le _
  · have htk_s : z_base.take s_start = z_base.take (s_start - 3) ++ [.B, .alpha ⟨0, hk1⟩, .B] := by
      have h3 : (z_base.drop (s_start - 3)).take 3 = [.B, .alpha ⟨0, hk1⟩, .B] := by
        apply List.ext_getElem?; intro j
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hge
        · simpa [List.getElem?_take, List.getElem?_drop] using hB3
        · simpa [List.getElem?_take, List.getElem?_drop, show s_start - 3 + 1 = s_start - 2 by omega] using hal2
        · simpa [List.getElem?_take, List.getElem?_drop, show s_start - 3 + 2 = s_start - 1 by omega] using hB1
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      calc z_base.take s_start
          = z_base.take (s_start - 3) ++ (z_base.drop (s_start - 3)).take 3 := by
              rw [← List.take_add, show s_start - 3 + 3 = s_start by omega]
        _ = z_base.take (s_start - 3) ++ [.B, .alpha ⟨0, hk1⟩, .B] := by rw [h3]
    set P_L := P_S - L_B
    have hpi_B : piWord r (sigmaIter k hk1 n [.B]) = [0, 0] ++ (M r (k + n)).map (tau r) :=
      piWord_sigmaIter_B_eq r n
    have hpi_al : piWord r (sigmaIter k hk1 n [.alpha ⟨0, hk1⟩]) = [0, 0] ++ M r n := by
      simpa using piWord_sigmaIter_alpha_fin r n ⟨0, hk1⟩
    have hsp3 : ([Sym.B, Sym.alpha ⟨0, hk1⟩, Sym.B] : List (Sym k)) =
        [Sym.B] ++ [Sym.alpha ⟨0, hk1⟩] ++ [Sym.B] := rfl
    have hPS_ge : L_B + Lval r n + L_B ≤ P_S := by
      dsimp only [P_S]; rw [htk_s, hsp3]
      simp only [sigmaIter_append, piWord_append, hpi_B, hpi_al, List.length_append,
        List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
    set S_L := [0, 0] ++ (M r (k + n)).map (tau r) ++ [0, 0] ++ M r n ++ [0, 0]
    have hSL_len : S_L.length = L_B + Lval r n + 2 := by
      simp only [S_L, List.length_append, List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
    have hSL_rev : S_L.reverse = ([0, 0] ++ M r n ++ [0, 0] ++ (M r (k + n)).map (tau r)) ++ [0, 0] := by
      have hpal1 : ((M r (k + n)).map (tau r)).reverse = (M r (k + n)).map (tau r) := by
        rw [← List.map_reverse, M_isPal hr (k + n)]
      have hpal2 : (M r n).reverse = M r n := M_isPal hr n
      simp [S_L, List.reverse_append, hpal1, hpal2, List.append_assoc]
    have hSL_slice : (F_f.drop (P_L + 2 - S_L.length)).take S_L.length = S_L := by
      have hF_sp : F_f = piWord r (sigmaIter k hk1 n (z_base.take (s_start - 3))) ++
          S_L ++ ((M r (k + n)).map (tau r) ++
            piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B]) ++
            piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split, htk_s, hsp3]
        simp only [sigmaIter_append, piWord_append, hpi_B, hpi_al, S_L, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 3)))).length = P_L + 2 - S_L.length := by
        have hlen_s : P_S = (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 3)))).length +
            L_B + Lval r n + L_B := by
          dsimp only [P_S]; rw [htk_s, hsp3]
          simp only [sigmaIter_append, piWord_append, hpi_B, hpi_al, List.length_append,
            List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
        omega
      rw [hF_sp, ← hpre_len, List.append_assoc (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 3)))),
          List.drop_left, List.take_left]
    set S_M := [0, 0] ++ M r (2 * k + n) ++ [0, 0]
    have hSM_len : S_M.length = Lval r (2 * k + n) + 2 := by
      simp only [S_M, List.length_append, List.length_cons, List.length_nil]; unfold Lval; omega
    have hSM_rev : S_M.reverse = ([0, 0] ++ M r (2 * k + n)) ++ [0, 0] := by
      have hpal3 : (M r (2 * k + n)).reverse = M r (2 * k + n) := M_isPal hr (2 * k + n)
      simp [S_M, List.reverse_append, hpal3, List.append_assoc]
    have hSM_slice : (F_f.drop (P_M + 2 - S_M.length)).take S_M.length = S_M := by
      rcases hW_suf_pi with ⟨prefW, hprefW⟩
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ prefW) ++
          S_M ++ ((M r (k + n)).map (tau r) ++
            piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split]
        simp only [piWord_append, ← hprefW, hpi_B, S_M, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ prefW).length =
          P_M + 2 - S_M.length := by
        have := congrArg List.length hprefW
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        simp only [List.length_append, P_M, P_S, L_W, hSM_len]; unfold Lval at hSM_len ⊢; omega
      rw [hF_sp, ← hpre_len, List.append_assoc (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ prefW),
          List.drop_left, List.take_left]
    rcases wing_mismatch_exists hr n (2 * k + n) (k + n) (by omega) (by omega) with ⟨d, hd, hne⟩
    have hd2 : 2 ≤ d := wing_mismatch_ge_two hne
    have h2Ln_le : 2 * Lval r n ≤ L_B := by
      have := Lval_shift_k_ge_16 hr n; rw [show n + (2 * r + 1) = k + n by omega] at this
      dsimp only [L_B]; omega
    have h2Ln_le2 : 2 * Lval r n ≤ Lval r (2 * k + n) := by
      have := Lval_mono hr (show k + n ≤ 2 * k + n by omega); omega
    have hgL := reverse_slice_getElem? (W := F_f) (S := S_L) (idx := P_L) (d := d) (by omega) hSL_slice (by omega)
    have hgM := reverse_slice_getElem? (W := F_f) (S := S_M) (idx := P_M) (d := d) (by omega) hSM_slice (by omega)
    rw [hSL_rev, List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; dsimp only [L_B] at h2Ln_le; unfold Lval at hd h2Ln_le; omega)] at hgL
    rw [hSM_rev, List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; unfold Lval at hd h2Ln_le2; omega)] at hgM
    have hF_ne : F_f[P_L + 1 - d]? ≠ F_f[P_M + 1 - d]? := by rw [hgL, hgM]; exact hne
    have hshift_d : P_L + 1 - d + p = P_M + 1 - d := by omega
    have hlt_pi0 : P_L + 1 - d < (piWord r (z.take i₀)).length := by
      by_contra hge; exact hF_ne (by rw [← hshift_d]; exact hF_f_sq (P_L + 1 - d) (by omega) (by omega))
    have hlen_iq : (piWord r (z.take (i₀ + q_z))).length = (piWord r (z.take i₀)).length + p := by
      rw [List.take_add, piWord_append, List.length_append, hp_eq]
    by_contra hlt_a
    exact hF_ne (by rw [← hshift_d]; exact hF_f_per (P_L + 1 - d) (by omega) (by omega))
  · have htk_s : z_base.take s_start = z_base.take (s_start - 2) ++ [.A, .beta i_fin] := by
      have h2 : (z_base.drop (s_start - 2)).take 2 = [.A, .beta i_fin] := by
        apply List.ext_getElem?; intro j
        rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
        · simpa [List.getElem?_take, List.getElem?_drop] using hA2
        · simpa [List.getElem?_take, List.getElem?_drop, show s_start - 2 + 1 = s_start - 1 by omega] using hbe1
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      calc z_base.take s_start
          = z_base.take (s_start - 2) ++ (z_base.drop (s_start - 2)).take 2 := by
              rw [← List.take_add, show s_start - 2 + 2 = s_start by omega]
        _ = z_base.take (s_start - 2) ++ [.A, .beta i_fin] := by rw [h2]
    have hpi_A : piWord r (sigmaIter k hk1 n [.A]) = [0, 0] ++ M r (k + n) :=
      (piWord_sigmaIter_A_and_beta0 r n).1
    have hpi_be : piWord r (sigmaIter k hk1 n [.beta i_fin]) = [0, 0] ++ (M r (n + i_fin.val)).map (tau r) :=
      piWord_sigmaIter_beta_fin r n i_fin
    have hpi_B : piWord r (sigmaIter k hk1 n [.B]) = [0, 0] ++ (M r (k + n)).map (tau r) :=
      piWord_sigmaIter_B_eq r n
    have hsp2 : ([Sym.A, Sym.beta i_fin] : List (Sym k)) = [Sym.A] ++ [Sym.beta i_fin] := rfl
    have hPS_ge : L_B + Lval r (n + i_fin.val) ≤ P_S := by
      dsimp only [P_S]; rw [htk_s, hsp2]
      simp only [sigmaIter_append, piWord_append, hpi_A, hpi_be, List.length_append,
        List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
    set S_L := [0, 0] ++ M r (k + n) ++ [0, 0] ++ (M r (n + i_fin.val)).map (tau r) ++ [0, 0]
    have hSL_len : S_L.length = L_B + Lval r (n + i_fin.val) + 2 := by
      simp only [S_L, List.length_append, List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
    have hSL_rev : S_L.reverse = (([0, 0] ++ M r (n + i_fin.val) ++ [0, 0] ++ (M r (k + n)).map (tau r)) ++ [0, 0]).map (tau r) := by
      have hpal1 : ((M r (n + i_fin.val)).map (tau r)).reverse = (M r (n + i_fin.val)).map (tau r) := by
        rw [← List.map_reverse, M_isPal hr (n + i_fin.val)]
      have hpal2 : (M r (k + n)).reverse = M r (k + n) := M_isPal hr (k + n)
      simp [S_L, List.reverse_append, hpal1, hpal2, tau_zero, List.map_map,
        Function.comp_def, tau_invol, List.append_assoc]
    have hSL_slice : (F_f.drop (P_S + 2 - S_L.length)).take S_L.length = S_L := by
      rcases hW_pre_pi with ⟨sufW, hsufW⟩
      have hF_sp : F_f = piWord r (sigmaIter k hk1 n (z_base.take (s_start - 2))) ++
          S_L ++ (M r (2 * k + n) ++ sufW ++ piWord r (sigmaIter k hk1 n [.B]) ++
            piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split, htk_s, hsp2]
        simp only [sigmaIter_append, piWord_append, hpi_A, hpi_be, ← hsufW, S_L, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 2)))).length = P_S + 2 - S_L.length := by
        have hlen_s : P_S = (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 2)))).length +
            L_B + Lval r (n + i_fin.val) := by
          dsimp only [P_S]; rw [htk_s, hsp2]
          simp only [sigmaIter_append, piWord_append, hpi_A, hpi_be, List.length_append,
            List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
        omega
      rw [hF_sp, ← hpre_len, List.append_assoc (piWord r (sigmaIter k hk1 n (z_base.take (s_start - 2)))),
          List.drop_left, List.take_left]
    set S_M := [0, 0] ++ (M r (k + n)).map (tau r) ++ [0, 0]
    have hSM_len : S_M.length = L_B + 2 := by
      simp only [S_M, List.length_append, List.length_cons, List.length_nil, List.length_map, L_B]; unfold Lval; omega
    have hSM_rev : S_M.reverse = (([0, 0] ++ M r (k + n)) ++ [0, 0]).map (tau r) := by
      have hpal1 : ((M r (k + n)).map (tau r)).reverse = (M r (k + n)).map (tau r) := by
        rw [← List.map_reverse, M_isPal hr (k + n)]
      simp [S_M, List.reverse_append, hpal1, tau_zero, List.append_assoc]
    have hSM_slice : (F_f.drop (P_M + L_B + 2 - S_M.length)).take S_M.length = S_M := by
      rcases hW_pre_pi with ⟨sufW, hsufW⟩
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ piWord r (sigmaIter k hk1 n W₀)) ++
          S_M ++ (M r (2 * k + n) ++ sufW ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split]
        simp only [piWord_append, hpi_B, ← hsufW, S_M, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ piWord r (sigmaIter k hk1 n W₀)).length =
          P_M + L_B + 2 - S_M.length := by
        simp only [List.length_append, P_M, P_S, L_W, hSM_len]; omega
      rw [hF_sp, ← hpre_len, List.append_assoc (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++ piWord r (sigmaIter k hk1 n W₀)),
          List.drop_left, List.take_left]
    rcases wing_mismatch_exists hr (n + i_fin.val) (k + n) (k + n) (by have := i_fin.isLt; omega) (by have := i_fin.isLt; omega) with
      ⟨d, hd, hne⟩
    have hd2 : 2 ≤ d := wing_mismatch_ge_two hne
    have h2L_le : 2 * Lval r (n + i_fin.val) ≤ L_B :=
      two_mul_Lval_le_of_lt hr (n := n) (m := n + i_fin.val) (by have := i_fin.isLt; omega)
    have hgL := reverse_slice_getElem? (W := F_f) (S := S_L) (idx := P_S) (d := d) (by omega) hSL_slice (by omega)
    have hgM := reverse_slice_getElem? (W := F_f) (S := S_M) (idx := P_M + L_B) (d := d) (by omega) hSM_slice (by omega)
    rw [hSL_rev, List.getElem?_map,
        List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; dsimp only [L_B] at h2L_le; unfold Lval at hd h2L_le; omega)] at hgL
    rw [hSM_rev, List.getElem?_map,
        List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; dsimp only [L_B] at h2L_le; unfold Lval at hd h2L_le; omega)] at hgM
    have hF_ne : F_f[P_S + 1 - d]? ≠ F_f[P_M + L_B + 1 - d]? := by
      rw [hgL, hgM]; intro heq_opt; exact hne (Option.map_injective (tau_injective r) heq_opt)
    have hshift_d : P_S + 1 - d + p = P_M + L_B + 1 - d := by omega
    have hlt_pi0 : P_S + 1 - d < (piWord r (z.take i₀)).length := by
      by_contra hge; exact hF_ne (by rw [← hshift_d]; exact hF_f_sq (P_S + 1 - d) (by omega) (by omega))
    have hlen_iq : (piWord r (z.take (i₀ + q_z))).length = (piWord r (z.take i₀)).length + p := by
      rw [List.take_add, piWord_append, List.length_append, hp_eq]
    by_contra hlt_a
    exact hF_ne (by rw [← hshift_d]; exact hF_f_per (P_S + 1 - d) (by omega) (by omega))

/-- Right wing-mismatch bound helper for `symbolic_square_overlap_bound`. -/
lemma symbolic_square_right_bound {r T i₀ p n a L s_start : ℕ} (hr : 2 ≤ r)
    (W₀ : List (Sym (2 * r + 1)))
    (z_base z_f : List (Sym (2 * r + 1))) (F_f : List ℕ)
    (hRF : RightFlankOK (2 * r + 1) (by omega) z_base (s_start + W₀.length + 1 + W₀.length))
    (hzf_split : z_f = sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start) ++
      sigmaIter (2 * r + 1) (by omega) n W₀ ++
      sigmaIter (2 * r + 1) (by omega) n [.B] ++
      sigmaIter (2 * r + 1) (by omega) n W₀ ++
      sigmaIter (2 * r + 1) (by omega) n (z_base.drop (s_start + W₀.length + 1 + W₀.length)))
    (hFf_def : F_f = piWord r z_f ++ [0, 0])
    (haL_le_F : a + L ≤ F_f.length)
    (hp_eq_sum : p = (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length + Lval r (2 * r + 1 + n))
    (ha_le : a ≤ (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length)
    (hi₀_lt_PM : (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length <
      (piWord r (sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start))).length +
      (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length)
    (hW_pre_pi : [0, 0] ++ M r (2 * (2 * r + 1) + n) <+: piWord r (sigmaIter (2 * r + 1) (by omega) n W₀))
    (hF_f_per : ∀ x, a ≤ x → x + p < a + L → F_f[x]? = F_f[x + p]?) :
    a + L ≤ (piWord r (sigmaIter (2 * r + 1) (by omega) n (z_base.take s_start))).length +
      (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length + Lval r (2 * r + 1 + n) +
      (piWord r (sigmaIter (2 * r + 1) (by omega) n W₀)).length +
      Lval r (2 * r + 1 + n) + 2 * Lval r n := by
  let k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set L_W := (piWord r (sigmaIter k hk1 n W₀)).length
  set L_B := Lval r (k + n)
  set P_S := (piWord r (sigmaIter k hk1 n (z_base.take s_start))).length
  set P_M := P_S + L_W
  set P_E := P_M + L_B + L_W
  set e_end := s_start + W₀.length + 1 + W₀.length
  change RightFlankOK k hk1 z_base e_end at hRF
  change z_f = sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
      sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) at hzf_split
  change p = L_W + L_B at hp_eq_sum
  change a ≤ (piWord r (z.take i₀)).length at ha_le
  change (piWord r (z.take i₀)).length < P_M at hi₀_lt_PM
  change [0, 0] ++ M r (2 * k + n) <+: piWord r (sigmaIter k hk1 n W₀) at hW_pre_pi
  have hLB_eq : (piWord r (sigmaIter k hk1 n [.B])).length = L_B := piWord_sigmaIter_B_length r n
  have hsnil : sigmaIter k hk1 n [] = [] := sigmaIter_nil k hk1 n
  have hL0 : 2 ≤ 2 * Lval r n := by unfold Lval; omega
  rcases hRF with hend | ⟨he2, hB0, hal1, hB2⟩ | ⟨i_fin, he1, hbe0, hA1⟩
  · have hdrop_nil : z_base.drop e_end = [] := List.drop_eq_nil_of_le hend.ge
    have hFlen : F_f.length = P_E + 2 := by
      rw [hFf_def, hzf_split, hdrop_nil, hsnil]
      simp only [piWord_append, List.length_append, List.length_cons, List.length_nil, hLB_eq]
      have hpi_nil : (piWord r ([] : List (Sym k))).length = 0 := rfl
      rw [hpi_nil]
    change a + L ≤ P_E + L_B + 2 * Lval r n
    omega
  · have hdp_e : z_base.drop e_end = [.B, .alpha ⟨0, hk1⟩, .B] ++ z_base.drop (e_end + 3) := by
      have h3 : (z_base.drop e_end).take 3 = [.B, .alpha ⟨0, hk1⟩, .B] := by
        apply List.ext_getElem?; intro j
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hge
        · simpa [List.getElem?_take, List.getElem?_drop] using hB0
        · simpa [List.getElem?_take, List.getElem?_drop] using hal1
        · simpa [List.getElem?_take, List.getElem?_drop] using hB2
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      calc z_base.drop e_end
          = (z_base.drop e_end).take 3 ++ (z_base.drop e_end).drop 3 := (List.take_append_drop _ _).symm
        _ = [.B, .alpha ⟨0, hk1⟩, .B] ++ z_base.drop (e_end + 3) := by rw [h3, List.drop_drop]
    have hpi_B : piWord r (sigmaIter k hk1 n [.B]) = [0, 0] ++ (M r (k + n)).map (tau r) :=
      piWord_sigmaIter_B_eq r n
    have hpi_al : piWord r (sigmaIter k hk1 n [.alpha ⟨0, hk1⟩]) = [0, 0] ++ M r n := by
      simpa using piWord_sigmaIter_alpha_fin r n ⟨0, hk1⟩
    rcases wing_mismatch_exists hr n (2 * k + n) (k + n) (by omega) (by omega) with ⟨d, hd, hne⟩
    have h2Ln_le : 2 * Lval r n ≤ L_B := by
      have := Lval_shift_k_ge_16 hr n; rw [show n + (2 * r + 1) = k + n by omega] at this
      dsimp only [L_B]; omega
    have h2Ln_le2 : 2 * Lval r n ≤ Lval r (2 * k + n) := by
      have := Lval_mono hr (show k + n ≤ 2 * k + n by omega); omega
    have hgM : F_f[P_M + L_B + d]? = ([0, 0] ++ M r (2 * k + n))[d]? := by
      rcases hW_pre_pi with ⟨sufW, hsufW⟩
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B])) ++
          ([0, 0] ++ M r (2 * k + n)) ++ (sufW ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split]; simp only [piWord_append, ← hsufW, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B])).length = P_M + L_B := by
        simp only [List.length_append, P_M, P_S, L_W, hLB_eq]
      rw [hF_sp, List.append_assoc, List.getElem?_append_right (by omega), hpre_len,
          Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; unfold Lval at hd h2Ln_le2; omega)]
    have hgE : F_f[P_E + L_B + d]? = ([0, 0] ++ M r n ++ [0, 0] ++ (M r (k + n)).map (tau r))[d]? := by
      have hsp3 : ([Sym.B, Sym.alpha ⟨0, hk1⟩, Sym.B] : List (Sym k)) =
          [Sym.B] ++ [Sym.alpha ⟨0, hk1⟩] ++ [Sym.B] := rfl
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B]) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B])) ++
          ([0, 0] ++ M r n ++ [0, 0] ++ (M r (k + n)).map (tau r)) ++
          (piWord r (sigmaIter k hk1 n (z_base.drop (e_end + 3))) ++ [0, 0]) := by
        rw [hFf_def, hzf_split, hdp_e, hsp3]
        simp only [sigmaIter_append, piWord_append, hpi_al, hpi_B, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B]) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B])).length = P_E + L_B := by
        simp only [List.length_append, P_E, P_M, P_S, L_W, hLB_eq]
      rw [hF_sp, List.append_assoc, List.getElem?_append_right (by omega), hpre_len,
          Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; dsimp only [L_B] at h2Ln_le; unfold Lval at hd h2Ln_le; omega)]
    have hF_ne : F_f[P_M + L_B + d]? ≠ F_f[P_E + L_B + d]? := by rw [hgM, hgE]; exact hne.symm
    have hshift_d : P_M + L_B + d + p = P_E + L_B + d := by omega
    by_contra hgt_end
    exact hF_ne (by rw [← hshift_d]; exact hF_f_per (P_M + L_B + d) (by omega) (by omega))
  · have hdp_e : z_base.drop e_end = [.beta i_fin, .A] ++ z_base.drop (e_end + 2) := by
      have h2 : (z_base.drop e_end).take 2 = [.beta i_fin, .A] := by
        apply List.ext_getElem?; intro j
        rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
        · simpa [List.getElem?_take, List.getElem?_drop] using hbe0
        · simpa [List.getElem?_take, List.getElem?_drop] using hA1
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      calc z_base.drop e_end
          = (z_base.drop e_end).take 2 ++ (z_base.drop e_end).drop 2 := (List.take_append_drop _ _).symm
        _ = [.beta i_fin, .A] ++ z_base.drop (e_end + 2) := by rw [h2, List.drop_drop]
    have hpi_B : piWord r (sigmaIter k hk1 n [.B]) = [0, 0] ++ (M r (k + n)).map (tau r) :=
      piWord_sigmaIter_B_eq r n
    have hpi_be : piWord r (sigmaIter k hk1 n [.beta i_fin]) = [0, 0] ++ (M r (n + i_fin.val)).map (tau r) :=
      piWord_sigmaIter_beta_fin r n i_fin
    have hpi_A : piWord r (sigmaIter k hk1 n [.A]) = [0, 0] ++ M r (k + n) :=
      (piWord_sigmaIter_A_and_beta0 r n).1
    rcases wing_mismatch_exists hr (n + i_fin.val) (k + n) (k + n) (by have := i_fin.isLt; omega) (by have := i_fin.isLt; omega) with
      ⟨d, hd, hne⟩
    have h2L_le : 2 * Lval r (n + i_fin.val) ≤ L_B :=
      two_mul_Lval_le_of_lt hr (n := n) (m := n + i_fin.val) (by have := i_fin.isLt; omega)
    have hgM : F_f[P_M + d]? = (([0, 0] ++ M r (k + n))[d]?).map (tau r) := by
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀)) ++
          ([0, 0] ++ (M r (k + n)).map (tau r)) ++
          (piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n (z_base.drop e_end)) ++ [0, 0]) := by
        rw [hFf_def, hzf_split]; simp only [piWord_append, hpi_B, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀)).length = P_M := by
        simp only [List.length_append, P_M, P_S, L_W]
      rw [hF_sp, List.append_assoc, List.getElem?_append_right (by omega), hpre_len,
          Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; dsimp only [L_B] at h2L_le; unfold Lval at hd h2L_le; omega)]
      have hmap : [0, 0] ++ (M r (k + n)).map (tau r) = ([0, 0] ++ M r (k + n)).map (tau r) := by simp [tau_zero]
      rw [hmap, List.getElem?_map]
    have hgE : F_f[P_E + d]? = (([0, 0] ++ M r (n + i_fin.val) ++ [0, 0] ++ (M r (k + n)).map (tau r))[d]?).map (tau r) := by
      have hsp2 : ([Sym.beta i_fin, Sym.A] : List (Sym k)) = [Sym.beta i_fin] ++ [Sym.A] := rfl
      have hF_sp : F_f = (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B]) ++
          piWord r (sigmaIter k hk1 n W₀)) ++
          ([0, 0] ++ (M r (n + i_fin.val)).map (tau r) ++ [0, 0] ++ M r (k + n)) ++
          (piWord r (sigmaIter k hk1 n (z_base.drop (e_end + 2))) ++ [0, 0]) := by
        rw [hFf_def, hzf_split, hdp_e, hsp2]
        simp only [sigmaIter_append, piWord_append, hpi_be, hpi_A, List.append_assoc]
      have hpre_len : (piWord r (sigmaIter k hk1 n (z_base.take s_start)) ++
          piWord r (sigmaIter k hk1 n W₀) ++ piWord r (sigmaIter k hk1 n [.B]) ++
          piWord r (sigmaIter k hk1 n W₀)).length = P_E := by
        simp only [List.length_append, P_E, P_M, P_S, L_W, hLB_eq]
      rw [hF_sp, List.append_assoc, List.getElem?_append_right (by omega), hpre_len,
          Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; dsimp only [L_B] at h2L_le; unfold Lval at hd h2L_le; omega)]
      have hmap : [0, 0] ++ (M r (n + i_fin.val)).map (tau r) ++ [0, 0] ++ M r (k + n) =
          ([0, 0] ++ M r (n + i_fin.val) ++ [0, 0] ++ (M r (k + n)).map (tau r)).map (tau r) := by
        simp [tau_zero, List.map_map, Function.comp_def, tau_invol, List.append_assoc]
      rw [hmap, List.getElem?_map]
    have hF_ne : F_f[P_M + d]? ≠ F_f[P_E + d]? := by
      rw [hgM, hgE]; intro heq_opt; exact hne (Option.map_injective (tau_injective r) heq_opt).symm
    have hshift_d : P_M + d + p = P_E + d := by omega
    by_contra hgt_end
    exact hF_ne (by rw [← hshift_d]; exact hF_f_per (P_M + d) (by omega) (by omega))

/-- **Lemma 4 (`symbolic_square_overlap_bound`):** Any periodic factor `v` of `F r (k + T)` with
    period `p = (piWord r ((z.drop i₀).take q_z)).length` aligned to a symbolic square
    `z[i₀ .. i₀ + q_z) = z[i₀ + q_z .. i₀ + 2 * q_z)` in `z = sigmaIter k hk T [.A]`
    satisfies `((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p`. -/
theorem symbolic_square_overlap_bound {r T : ℕ} (hr : 2 ≤ r)
    {pre v suf : List ℕ} (heq : pre ++ v ++ suf = F r (2 * r + 1 + T))
    {i₀ q_z p : ℕ} (hq1 : 1 ≤ q_z)
    (hbound : i₀ + 2 * q_z ≤ (sigmaIter (2 * r + 1) (by omega) T [.A]).length)
    (hsq : ((sigmaIter (2 * r + 1) (by omega) T [.A]).drop i₀).take q_z =
           ((sigmaIter (2 * r + 1) (by omega) T [.A]).drop (i₀ + q_z)).take q_z)
    (hp_eq : p = (piWord r (((sigmaIter (2 * r + 1) (by omega) T [.A]).drop i₀).take q_z)).length)
    (hper : HasPeriod v p)
    (ha_le : pre.length ≤ (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take i₀)).length)
    (hb_le : (piWord r ((sigmaIter (2 * r + 1) (by omega) T [.A]).take (i₀ + q_z))).length ≤
              pre.length + v.length) :
    ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
  by_cases hle2p : v.length ≤ 2 * p
  · nlinarith [hper.1]
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set a := pre.length
  set L := v.length
  set O := L - 2 * p
  rcases sigma_square_structure k hk2 T i₀ q_z hq1 hbound hsq with
    ⟨n, hn, s_flip, W₀, s_start, hW_pre, hW_suf, hqz_len, he_le, hbM_B,
     hslice1, hslice2, hLF, hRF, hpS_lt, hi₀_lt⟩
  set z_base := if s_flip then (sigmaIter k hk1 (T - n) [.A]).map flipSym
                else sigmaIter k hk1 (T - n) [.A]
  set b_M := s_start + W₀.length
  set e_end := b_M + 1 + W₀.length
  set p_S := (sigmaIter k hk1 n (z_base.take s_start)).length
  set z_f := sigmaIter k hk1 n z_base
  have hz_f_eq : z_f = if s_flip then z.map flipSym else z := by
    dsimp only [z_f, z_base, z]
    cases s_flip
    · simp [← sigmaIter_add, show n + (T - n) = T by omega]
    · simp [sigmaIter_map_flip, ← sigmaIter_add, show n + (T - n) = T by omega]
  set F_f := piWord r z_f ++ [0, 0]
  have hF_f_eq : F_f = if s_flip then (F r (k + T)).map (tau r) else F r (k + T) := by
    dsimp only [F_f, k]; rw [hz_f_eq, ← piWord_sigmaIter_A_F r T]
    cases s_flip
    · rfl
    · simp only [↓reduceIte, List.map_append, piWord_map_flip, List.map_cons, List.map_nil, tau_zero]; rfl
  have hF_f_len : F_f.length = (F r (k + T)).length := by
    rw [hF_f_eq]; cases s_flip <;> simp
  have hF_f_per : ∀ x, a ≤ x → x + p < a + L → F_f[x]? = F_f[x + p]? := by
    intro x hx1 hx2
    have horig : (F r (k + T))[x]? = (F r (k + T))[x + p]? := by
      have h1 : (F r (k + T))[x]? = v[x - a]? := by
        rw [← heq, List.append_assoc, List.getElem?_append_right hx1, List.getElem?_append_left (by omega)]
      have h2 : (F r (k + T))[x + p]? = v[x - a + p]? := by
        rw [← heq, List.append_assoc, List.getElem?_append_right (by omega),
            show x + p - a = x - a + p by omega, List.getElem?_append_left (by omega)]
      rw [h1, h2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some (hper.2 (x - a) (by omega))
    rw [hF_f_eq]; cases s_flip
    · exact horig
    · simp only [↓reduceIte, List.getElem?_map, horig]
  have hpi_flip : ∀ w : List (Sym k), (piWord r (w.map flipSym)).length = (piWord r w).length := by
    intro w; rw [piWord_map_flip, List.length_map]
  have hpi_zf_take : ∀ t, (piWord r (z_f.take t)).length = (piWord r (z.take t)).length := by
    intro t; rw [hz_f_eq]; cases s_flip
    · rfl
    · simp only [↓reduceIte, ← List.map_take, hpi_flip]
  have hF_f_sq : ∀ x, (piWord r (z.take i₀)).length ≤ x →
      x < (piWord r (z.take (i₀ + q_z))).length → F_f[x]? = F_f[x + p]? := by
    intro x hx1 hx2
    have hsp : z = z.take i₀ ++ (z.drop i₀).take q_z ++ (z.drop (i₀ + q_z)).take q_z ++ z.drop (i₀ + 2 * q_z) := by
      calc z = z.take (i₀ + 2 * q_z) ++ z.drop (i₀ + 2 * q_z) := (List.take_append_drop _ _).symm
        _ = z.take (i₀ + q_z) ++ (z.drop (i₀ + q_z)).take q_z ++ z.drop (i₀ + 2 * q_z) := by
              rw [show i₀ + 2 * q_z = (i₀ + q_z) + q_z by omega, List.take_add]
        _ = z.take i₀ ++ (z.drop i₀).take q_z ++ (z.drop (i₀ + q_z)).take q_z ++ z.drop (i₀ + 2 * q_z) := by
              rw [List.take_add]
    have hlen_iq : (piWord r (z.take (i₀ + q_z))).length = (piWord r (z.take i₀)).length + p := by
      rw [List.take_add, piWord_append, List.length_append, hp_eq]
    have horig : (F r (k + T))[x]? = (F r (k + T))[x + p]? := by
      rw [← piWord_sigmaIter_A_F r T]
      change (piWord r z ++ [0, 0])[x]? = (piWord r z ++ [0, 0])[x + p]?
      have hpi_sp : piWord r z = piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z) ++
          piWord r ((z.drop i₀).take q_z) ++ piWord r (z.drop (i₀ + 2 * q_z)) := by
        conv_lhs => rw [hsp]
        simp only [piWord_append, hsq]
      rw [hpi_sp]
      have h1 : (piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z) ++
          piWord r ((z.drop i₀).take q_z) ++ piWord r (z.drop (i₀ + 2 * q_z)) ++ [0, 0])[x]? =
          (piWord r ((z.drop i₀).take q_z))[x - (piWord r (z.take i₀)).length]? := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_right hx1, List.getElem?_append_left (by omega)]
      have h2 : (piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z) ++
          piWord r ((z.drop i₀).take q_z) ++ piWord r (z.drop (i₀ + 2 * q_z)) ++ [0, 0])[x + p]? =
          (piWord r ((z.drop i₀).take q_z))[x - (piWord r (z.take i₀)).length]? := by
        have hrew : piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z) ++
            piWord r ((z.drop i₀).take q_z) ++ piWord r (z.drop (i₀ + 2 * q_z)) ++ [0, 0] =
            (piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z)) ++
            (piWord r ((z.drop i₀).take q_z) ++ (piWord r (z.drop (i₀ + 2 * q_z)) ++ [0, 0])) := by
          simp [List.append_assoc]
        rw [hrew, List.getElem?_append_right (by simp [← hp_eq]; omega),
            show x + p - (piWord r (z.take i₀) ++ piWord r ((z.drop i₀).take q_z)).length =
              x - (piWord r (z.take i₀)).length by simp [← hp_eq]; omega,
            List.getElem?_append_left (by rw [← hp_eq]; omega)]
      rw [h1, h2]
    rw [hF_f_eq]; cases s_flip
    · exact horig
    · simp only [↓reduceIte, List.getElem?_map, horig]
  have hzb_split : z_base = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by
    have h1 : z_base.take b_M = z_base.take s_start ++ W₀ := by rw [← hslice1, ← List.take_add]
    have hbM_lt : b_M < z_base.length := by omega
    have h2 : z_base.take e_end = z_base.take b_M ++ [.B] ++ W₀ := by
      calc z_base.take e_end = z_base.take (b_M + 1) ++ (z_base.drop (b_M + 1)).take W₀.length := List.take_add
        _ = z_base.take b_M ++ [.B] ++ W₀ := by rw [hslice2, List.take_succ_eq_append_getElem hbM_lt, getElem_of_getElem?_eq_some hbM_lt hbM_B]
    calc z_base = z_base.take e_end ++ z_base.drop e_end := (List.take_append_drop _ _).symm
      _ = z_base.take s_start ++ W₀ ++ [.B] ++ W₀ ++ z_base.drop e_end := by rw [h2, h1]
  have hzf_split : z_f = sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
      sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) := by
    dsimp only [z_f]; conv_lhs => rw [hzb_split]; simp only [sigmaIter_append]
  set L_W := (piWord r (sigmaIter k hk1 n W₀)).length
  set L_B := Lval r (k + n)
  have hLB_eq : (piWord r (sigmaIter k hk1 n [.B])).length = L_B := piWord_sigmaIter_B_length r n
  have hqz_sum : q_z = (sigmaIter k hk1 n W₀).length + (sigmaIter k hk1 n [.B]).length := by
    rw [hqz_len]
    have h1 : sigmaIter k hk1 n (.B :: W₀) = sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ := by
      rw [← sigmaIter_append]; rfl
    rw [h1, List.length_append]; omega
  have hp_eq_sum : p = L_W + L_B := by
    have hp1 : p = (piWord r ((z_f.drop i₀).take q_z)).length := by
      rw [hp_eq, hz_f_eq]; cases s_flip
      · rfl
      · simp only [↓reduceIte, ← List.map_drop, ← List.map_take, hpi_flip]
    have hp2 : (piWord r ((z_f.drop p_S).take q_z)).length = L_W + L_B := by
      have hslice : (z_f.drop p_S).take q_z = sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B] := by
        rw [hzf_split]
        have hrew : sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
            sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) =
            sigmaIter k hk1 n (z_base.take s_start) ++
            ((sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B]) ++
              (sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end))) := by simp [List.append_assoc]
        rw [hrew, List.drop_left]
        have hlen_wb : (sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n [.B]).length = q_z := by simp [hqz_sum]
        rw [← hlen_wb, List.take_left]
      rw [hslice, piWord_append, List.length_append, hLB_eq]
    rw [hp1, ← hp2]
    apply flatMap_length_of_periodic_shift (piBlock r) (z := z_f)
    · rw [hz_f_eq]; cases s_flip <;> simp <;> omega
    · rw [hzf_split]; simp only [List.length_append]; omega
    · intro j hj1 hj2
      by_cases hja : i₀ ≤ j
      · have hsq_j : z[j]? = z[j + q_z]? := by
          have := congrArg (fun l => l[j - i₀]?) hsq
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop,
              show i₀ + (j - i₀) = j by omega,
              show i₀ + q_z + (j - i₀) = j + q_z by omega] at this
          exact this
        rw [hz_f_eq]; cases s_flip
        · exact hsq_j
        · simp only [↓reduceIte, List.getElem?_map, hsq_j]
      · set uW := sigmaIter k hk1 n W₀
        set uB := sigmaIter k hk1 n [.B]
        have hqz_wb : q_z = uW.length + uB.length := hqz_sum
        have hg1 : z_f[j]? = uW[j - p_S]? := by
          rw [hzf_split]; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
        have hg2 : z_f[j + q_z]? = uW[j - p_S]? := by
          rw [hzf_split]
          have hrew : sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB ++ uW ++
              sigmaIter k hk1 n (z_base.drop e_end) =
              (sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB) ++
              (uW ++ sigmaIter k hk1 n (z_base.drop e_end)) := by simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp only [List.length_append]; change p_S + uW.length + uB.length ≤ j + q_z; omega)]
          have hsub : j + q_z - (sigmaIter k hk1 n (z_base.take s_start) ++ uW ++ uB).length = j - p_S := by
            simp only [List.length_append]; change j + q_z - (p_S + uW.length + uB.length) = j - p_S; omega
          rw [hsub, List.getElem?_append_left (by omega)]
        rw [hg1, hg2]
  set P_S := (piWord r (sigmaIter k hk1 n (z_base.take s_start))).length
  set P_M := P_S + L_W
  set P_E := P_M + L_B + L_W
  have hpi_strict : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ z_f.length →
      (piWord r (z_f.take t₁)).length < (piWord r (z_f.take t₂)).length := by
    intro t₁ t₂ h12 h2
    have hsp : z_f.take t₂ = z_f.take t₁ ++ (z_f.drop t₁).take (t₂ - t₁) := by
      rw [← List.take_add, show t₁ + (t₂ - t₁) = t₂ by omega]
    rw [hsp, piWord_append, List.length_append]
    have hne : (z_f.drop t₁).take (t₂ - t₁) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hcons⟩
    rw [hcons]; simp only [piWord, List.flatMap_cons, List.length_append]
    have : 0 < (piBlock r x).length := by cases x <;> simp [piBlock]
    omega
  have hPS_eq_zf : P_S = (piWord r (z_f.take p_S)).length := by
    have htk : z_f.take p_S = sigmaIter k hk1 n (z_base.take s_start) := by
      rw [hzf_split]; simp only [List.append_assoc]; exact List.take_left
    rw [htk]
  have hPM_eq_zf : P_M = (piWord r (z_f.take (p_S + (sigmaIter k hk1 n W₀).length))).length := by
    have htk : z_f.take (p_S + (sigmaIter k hk1 n W₀).length) =
        sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ := by
      rw [hzf_split]
      have hrew : sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀ ++
          sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end) =
          (sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀) ++
          (sigmaIter k hk1 n [.B] ++ sigmaIter k hk1 n W₀ ++ sigmaIter k hk1 n (z_base.drop e_end)) := by
        simp [List.append_assoc]
      rw [hrew]
      have hlen : (sigmaIter k hk1 n (z_base.take s_start) ++ sigmaIter k hk1 n W₀).length =
          p_S + (sigmaIter k hk1 n W₀).length := by simp [p_S]
      rw [← hlen, List.take_left]
    rw [htk, piWord_append, List.length_append]
  have hPS_lt_iq : P_S < (piWord r (z.take (i₀ + q_z))).length := by
    rw [hPS_eq_zf, ← hpi_zf_take (i₀ + q_z)]
    exact hpi_strict p_S (i₀ + q_z) hpS_lt (by rw [hz_f_eq]; cases s_flip <;> simp <;> omega)
  have hi₀_lt_PM : (piWord r (z.take i₀)).length < P_M := by
    rw [hPM_eq_zf, ← hpi_zf_take i₀]
    exact hpi_strict i₀ (p_S + (sigmaIter k hk1 n W₀).length) hi₀_lt (by rw [hzf_split]; simp [p_S])
  have hW_pre_pi : [0, 0] ++ M r (2 * k + n) <+: piWord r (sigmaIter k hk1 n W₀) := by
    rcases hW_pre with ⟨rest, hrest⟩
    refine ⟨piWord r (sigmaIter k hk1 n rest), ?_⟩
    rw [← hrest, sigmaIter_append, ← sigmaIter_add, piWord_append, (piWord_sigmaIter_A_and_beta0 r (n + k)).1]
    rw [show 2 * r + 1 + (n + k) = 2 * k + n by omega]
  have hW_suf_pi : [0, 0] ++ M r (2 * k + n) <:+ piWord r (sigmaIter k hk1 n W₀) := by
    rcases hW_suf with ⟨rest, hrest⟩
    refine ⟨piWord r (sigmaIter k hk1 n rest), ?_⟩
    rw [← hrest, sigmaIter_append, ← sigmaIter_add, piWord_append, (piWord_sigmaIter_A_and_beta0 r (n + k)).1]
    rw [show 2 * r + 1 + (n + k) = 2 * k + n by omega]
  have hLW_ge : Lval r (2 * k + n) ≤ L_W := by
    rcases hW_pre_pi with ⟨rest, hrest⟩
    have := congrArg List.length hrest
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    unfold Lval; omega
  have hleft_bound : P_S ≤ a + L_B + 2 * Lval r n :=
    symbolic_square_left_bound hr s_flip W₀ z_base z_f F_f hLF hzf_split rfl hp_eq hp_eq_sum
      hPS_lt_iq hi₀_lt_PM ha_le hb_le hW_pre_pi hW_suf_pi hF_f_per hF_f_sq
  have hright_bound : a + L ≤ P_E + L_B + 2 * Lval r n := by
    have haL_le_F : a + L ≤ F_f.length := by
      rw [hF_f_len]; have := congrArg List.length heq; simp only [List.length_append] at this; omega
    exact symbolic_square_right_bound hr W₀ z_base z_f F_f hRF hzf_split rfl haL_le_F hp_eq_sum
      ha_le hi₀_lt_PM hW_pre_pi hF_f_per
  have hO_le : O ≤ L_B + 4 * Lval r n := by
    have : P_E - P_S + L_B = 2 * p := by omega
    omega
  have h16 : 16 * Lval r n ≤ L_B := by
    have := Lval_shift_k_ge_16 hr n; rw [show n + (2 * r + 1) = k + n by omega] at this; exact this
  have h2k : 2 ^ k * L_B ≤ Lval r (2 * k + n) := by
    have := Lval_ge_pow_mul (r := r) (n := k + n) (by omega) k
    rw [show k + n + k = 2 * k + n by omega] at this; exact this
  have h2k_eq : 2 ^ k = 2 * 4 ^ r := by
    dsimp only [k]; rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
  have hR_len : 6 * (R r).length = 7 * 4 ^ r - 16 := R_length_formula hr
  have h4r_ge : 16 ≤ 4 ^ r := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h48 : 48 * ((R r).length + 1) * O ≤ 48 * p := by
    have h1 : 4 * O ≤ 5 * L_B := by omega
    have h2 : 48 * ((R r).length + 1) * O ≤ 60 * ((R r).length + 1) * L_B := by
      calc 48 * ((R r).length + 1) * O = 12 * ((R r).length + 1) * (4 * O) := by ring
        _ ≤ 12 * ((R r).length + 1) * (5 * L_B) := Nat.mul_le_mul_left _ h1
        _ = 60 * ((R r).length + 1) * L_B := by ring
    have h4 : 60 * ((R r).length + 1) ≤ 70 * 4 ^ r := by omega
    have h4L : 60 * ((R r).length + 1) * L_B ≤ 96 * 4 ^ r * L_B :=
      Nat.mul_le_mul_right L_B (by omega)
    have h5 : 96 * 4 ^ r * L_B ≤ 48 * Lval r (2 * k + n) := by
      rw [h2k_eq] at h2k
      calc 96 * 4 ^ r * L_B = 48 * (2 * 4 ^ r * L_B) := by ring
        _ ≤ 48 * Lval r (2 * k + n) := Nat.mul_le_mul_left 48 h2k
    have h6 : 48 * Lval r (2 * k + n) ≤ 48 * p := Nat.mul_le_mul_left 48 (by omega)
    omega
  have h48' : 48 * (((R r).length + 1) * O) ≤ 48 * p := by rw [← mul_assoc]; exact h48
  have hgoal : ((R r).length + 1) * O ≤ p := by omega
  have hL_eq : L = 2 * p + O := by omega
  rw [hL_eq]
  calc ((R r).length + 1) * (2 * p + O)
      = (2 * (R r).length + 2) * p + ((R r).length + 1) * O := by ring
    _ ≤ (2 * (R r).length + 2) * p + p := Nat.add_le_add_left hgoal _
    _ = (2 * (R r).length + 3) * p := by ring

lemma top_alpha_beta_arith {r : ℕ} (hr : 2 ≤ r) :
    ((R r).length + 1) * (2 * (R r).length + 5) ≤ Lval r (2 * r + 1 + 2 * r) := by
  have hL := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) (2 * r)
  rw [Lval_k, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at hL
  have hR := R_length_formula hr
  have hR16 := R_length_ge_sixteen hr
  have h6 : 6 * (((R r).length + 1) * (2 * (R r).length + 5)) ≤ 6 * (4 ^ r * (4 * (R r).length + 6)) := by
    have h1 : 6 * ((R r).length + 1) ≤ 7 * 4 ^ r := by omega
    have h2 : 7 * (2 * (R r).length + 5) ≤ 6 * (4 * (R r).length + 6) := by omega
    calc 6 * (((R r).length + 1) * (2 * (R r).length + 5))
        = (6 * ((R r).length + 1)) * (2 * (R r).length + 5) := by ring
      _ ≤ (7 * 4 ^ r) * (2 * (R r).length + 5) := Nat.mul_le_mul_right _ h1
      _ = 4 ^ r * (7 * (2 * (R r).length + 5)) := by ring
      _ ≤ 4 ^ r * (6 * (4 * (R r).length + 6)) := Nat.mul_le_mul_left _ h2
      _ = 6 * (4 ^ r * (4 * (R r).length + 6)) := by ring
  omega

lemma dist_AB_to_top_alpha_beta_ge {r T : ℕ} (hr : 2 ≤ r) {p₀ p₁ : ℕ}
    (hp₀ : p₀ < (sigmaIter (2 * r + 1) (by omega) T [.A]).length)
    (hp₁ : p₁ < (sigmaIter (2 * r + 1) (by omega) T [.A]).length)
    (hcase : ((sigmaIter (2 * r + 1) (by omega) T [.A])[p₀]'hp₀ = .A ∧
              (sigmaIter (2 * r + 1) (by omega) T [.A])[p₁]'hp₁ = .alpha ⟨2 * r, by omega⟩) ∨
             ((sigmaIter (2 * r + 1) (by omega) T [.A])[p₀]'hp₀ = .B ∧
              (sigmaIter (2 * r + 1) (by omega) T [.A])[p₁]'hp₁ = .beta ⟨2 * r, by omega⟩)) :
    let z := sigmaIter (2 * r + 1) (by omega) T [.A]
    (p₀ < p₁ → Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop p₀).take (p₁ - p₀))).length) ∧
    (p₁ < p₀ → Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop p₁).take (p₀ - p₁))).length) := by
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  have hfl := sigmaIter_A_flanking k hk1 T
  have hQlt := (sigmaIter_A_Q_level_lt k hk1 (j := 2 * r) (by omega)).1
  rcases hcase with ⟨hA, hal⟩ | ⟨hB, hbe⟩
  · rcases hfl.2 p₁ ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hal]) with ⟨hw_le, hleft, hright⟩
    set w := sigmaIter k hk1 (2 * r) [.B]
    change (z.drop (p₁ - w.length)).take w.length = w at hleft
    change (z.drop (p₁ + 1)).take w.length = w at hright
    have hA_not_w : Sym.A ∉ w := by
      intro hmem
      have hw_f : w = (sigmaIter k hk1 (2 * r) [.A]).map flipSym := by rw [← sigmaIter_map_flip]; rfl
      rw [hw_f, List.mem_map] at hmem
      rcases hmem with ⟨y, hy_mem, hy_eq⟩
      have hyB : y = .B := by cases y <;> simp [flipSym] at hy_eq; rfl
      exact hQlt (hyB ▸ hy_mem)
    constructor
    · intro hlt
      have hp₀_lt : p₀ < p₁ - w.length := by
        by_contra hge
        have hidx : p₀ - (p₁ - w.length) < w.length := by omega
        have hget : w[p₀ - (p₁ - w.length)]'hidx = .A := by
          have hget_w : ((z.drop (p₁ - w.length)).take w.length)[p₀ - (p₁ - w.length)]? = some .A := by
            rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
                show p₁ - w.length + (p₀ - (p₁ - w.length)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hA]
          rw [hleft] at hget_w
          exact getElem_of_getElem?_eq_some hidx hget_w
        exact hA_not_w (hget ▸ List.getElem_mem hidx)
      have hw_sub : w <:+ (z.drop p₀).take (p₁ - p₀) := by
        refine ⟨((z.drop p₀).take (p₁ - p₀)).take (p₁ - w.length - p₀), ?_⟩
        have hdp : ((z.drop p₀).take (p₁ - p₀)).drop (p₁ - w.length - p₀) = w := by
          rw [List.drop_take, List.drop_drop, show p₀ + (p₁ - w.length - p₀) = p₁ - w.length by omega,
              show p₁ - p₀ - (p₁ - w.length - p₀) = w.length by omega, hleft]
        conv_lhs => arg 2; rw [← hdp]
        exact List.take_append_drop _ _
      rcases hw_sub with ⟨pref, hpref⟩
      rw [← hpref, piWord_append, List.length_append, piWord_sigmaIter_B_length]; omega
    · intro hlt
      have hp₀_ge : p₁ + 1 + w.length ≤ p₀ := by
        by_contra hlt'
        have hidx : p₀ - (p₁ + 1) < w.length := by omega
        have hget : w[p₀ - (p₁ + 1)]'hidx = .A := by
          apply getElem_of_getElem?_eq_some
          rw [← hright, List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p₁ + 1 + (p₀ - (p₁ + 1)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hA]
        exact hA_not_w (hget ▸ List.getElem_mem hidx)
      have hw_sub : w <:+: (z.drop p₁).take (p₀ - p₁) := by
        refine ⟨[z[p₁]'hp₁], ((z.drop p₁).take (p₀ - p₁)).drop (1 + w.length), ?_⟩
        have h1 : ((z.drop p₁).take (p₀ - p₁)).take (1 + w.length) = [z[p₁]'hp₁] ++ w := by
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_eq_getElem_cons hp₁,
              show 1 + w.length = w.length + 1 by omega, List.take_succ_cons, hright]; rfl
        rw [← h1, List.take_append_drop]
      rcases hw_sub with ⟨u1, u2, hu⟩
      rw [← hu, piWord_append, piWord_append, List.length_append, List.length_append, piWord_sigmaIter_B_length]; omega
  · rcases hfl.1 p₁ ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hbe]) with ⟨hw_le, hleft, hright⟩
    set w := sigmaIter k hk1 (2 * r) [.A]
    change (z.drop (p₁ - w.length)).take w.length = w at hleft
    change (z.drop (p₁ + 1)).take w.length = w at hright
    constructor
    · intro hlt
      have hp₀_lt : p₀ < p₁ - w.length := by
        by_contra hge
        have hidx : p₀ - (p₁ - w.length) < w.length := by omega
        have hget : w[p₀ - (p₁ - w.length)]'hidx = .B := by
          have hget_w : ((z.drop (p₁ - w.length)).take w.length)[p₀ - (p₁ - w.length)]? = some .B := by
            rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
                show p₁ - w.length + (p₀ - (p₁ - w.length)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hB]
          rw [hleft] at hget_w
          exact getElem_of_getElem?_eq_some hidx hget_w
        exact hQlt (hget ▸ List.getElem_mem hidx)
      have hw_sub : w <:+ (z.drop p₀).take (p₁ - p₀) := by
        refine ⟨((z.drop p₀).take (p₁ - p₀)).take (p₁ - w.length - p₀), ?_⟩
        have hdp : ((z.drop p₀).take (p₁ - p₀)).drop (p₁ - w.length - p₀) = w := by
          rw [List.drop_take, List.drop_drop, show p₀ + (p₁ - w.length - p₀) = p₁ - w.length by omega,
              show p₁ - p₀ - (p₁ - w.length - p₀) = w.length by omega, hleft]
        conv_lhs => arg 2; rw [← hdp]
        exact List.take_append_drop _ _
      rcases hw_sub with ⟨pref, hpref⟩
      rw [← hpref, piWord_append, List.length_append, piWord_sigmaIter_A_length]; omega
    · intro hlt
      have hp₀_ge : p₁ + 1 + w.length ≤ p₀ := by
        by_contra hlt'
        have hidx : p₀ - (p₁ + 1) < w.length := by omega
        have hget : w[p₀ - (p₁ + 1)]'hidx = .B := by
          apply getElem_of_getElem?_eq_some
          rw [← hright, List.getElem?_take_of_lt hidx, List.getElem?_drop,
              show p₁ + 1 + (p₀ - (p₁ + 1)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hB]
        exact hQlt (hget ▸ List.getElem_mem hidx)
      have hw_sub : w <:+: (z.drop p₁).take (p₀ - p₁) := by
        refine ⟨[z[p₁]'hp₁], ((z.drop p₁).take (p₀ - p₁)).drop (1 + w.length), ?_⟩
        have h1 : ((z.drop p₁).take (p₀ - p₁)).take (1 + w.length) = [z[p₁]'hp₁] ++ w := by
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_eq_getElem_cons hp₁,
              show 1 + w.length = w.length + 1 by omega, List.take_succ_cons, hright]; rfl
        rw [← h1, List.take_append_drop]
      rcases hw_sub with ⟨u1, u2, hu⟩
      rw [← hu, piWord_append, piWord_append, List.length_append, List.length_append, piWord_sigmaIter_A_length]; omega

/-- **Block-to-Symbol Square Lift:** Given `s₀ = expPos t₀`, `s₀ + q = expPos t₁` (`q ≥ 2`),
    and `bs[s₀ .. s₀ + q) = bs[s₀ + q .. s₀ + 2 * q)`:
    either `z[t₀ .. t₁) = z[t₁ .. t₁ + (t₁ - t₀))`, OR `z[t₀ .. t₁ - 1) = z[t₁ .. t₂ - 1)` and
    `(z[t₁ - 1], z[t₂ - 1]) ∈ {(alpha (k - 1), A), (beta (k - 1), B)}`. -/
lemma expandWord_block_square_lift {k : ℕ} {hk : 2 ≤ k} {z : List (Sym k)} (hz : ValidZ k (by omega) z)
    {t₀ t₁ s₀ q : ℕ} (ht01 : t₀ < t₁) (ht1 : t₁ < z.length) (hq2 : 2 ≤ q)
    (hs0 : s₀ = (expandWord k (by omega) (z.take t₀)).length)
    (hsq0 : s₀ + q = (expandWord k (by omega) (z.take t₁)).length)
    (hbd0 : s₀ + 2 * q ≤ (expandWord k (by omega) z).length)
    (hbl0 : ∀ j (hj : j < q),
      (expandWord k (by omega) z)[s₀ + j]'(by omega) =
      (expandWord k (by omega) z)[s₀ + q + j]'(by omega)) :
    let hk1 : 1 ≤ k := by omega
    ∃ (ht2_le : t₁ + (t₁ - t₀) ≤ z.length),
      (z.drop t₀).take (t₁ - t₀ - 1) = (z.drop t₁).take (t₁ - t₀ - 1) ∧
      (expandWord k hk1 (z.take (t₁ + (t₁ - t₀ - 1)))).length =
        (expandWord k hk1 (z.take (t₁ - 1))).length + q ∧
      (z[t₁ - 1]'(by omega) = z[t₁ + (t₁ - t₀ - 1)]'(by omega) ∨
       (z[t₁ - 1]'(by omega) = .alpha ⟨k - 1, by omega⟩ ∧ z[t₁ + (t₁ - t₀ - 1)]'(by omega) = .A) ∨
       (z[t₁ - 1]'(by omega) = .beta ⟨k - 1, by omega⟩ ∧ z[t₁ + (t₁ - t₀ - 1)]'(by omega) = .B)) := by
  have hk1 : 1 ≤ k := by omega
  set bs := expandWord k hk1 z
  have hget_bs : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (expandSym k hk1 (z[t]'ht)).length),
      bs[(expandWord k hk1 (z.take t)).length + d]? = some ((expandSym k hk1 (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (expandSym k hk1) z ht hd
  have hstep : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  have hpos_sym : ∀ x : Sym k, 0 < (expandSym k hk1 x).length := by intro x; cases x <;> simp [expandSym]
  have hmono : ∀ a b, a < b → b ≤ z.length →
      (expandWord k hk1 (z.take a)).length < (expandWord k hk1 (z.take b)).length := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      have hs := hstep m (by omega); have hp := hpos_sym (z[m]'(by omega))
      by_cases ham : a = m
      · subst ham; omega
      · exact (ih (by omega) (by omega)).trans (by omega)
  have hind : ∀ m, m ≤ t₁ - t₀ - 1 →
      t₁ + m < z.length ∧
      (z.drop t₀).take m = (z.drop t₁).take m ∧
      (expandWord k hk1 (z.take (t₁ + m))).length = (expandWord k hk1 (z.take (t₀ + m))).length + q := by
    intro m
    induction m with
    | zero => intro _; exact ⟨ht1, by simp, by simp [← hs0, ← hsq0]⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨ht1m, htk, hpos⟩
      have ht0m : t₀ + m < t₁ - 1 := by omega
      have ht0m_lt : t₀ + m < z.length := by omega
      set pos0 := (expandWord k hk1 (z.take (t₀ + m))).length
      have hpos0_ge : s₀ ≤ pos0 := by
        rw [hs0]; rcases eq_or_lt_of_le (show t₀ ≤ t₀ + m by omega) with he | hlt
        · rw [he]
        · exact (hmono _ _ hlt (by omega)).le
      have hpos0_lt1 : pos0 + (expandSym k hk1 (z[t₀ + m]'ht0m_lt)).length < s₀ + q := by
        rw [hsq0, ← hstep (t₀ + m) ht0m_lt]
        exact hmono (t₀ + m + 1) t₁ (by omega) (by omega)
      have hpos0_len_pos : 0 < (expandSym k hk1 (z[t₀ + m]'ht0m_lt)).length := hpos_sym _
      have hb0_eq : bs[pos0]'(by omega) = bs[pos0 + q]'(by omega) := by
        simpa [show s₀ + (pos0 - s₀) = pos0 by omega, show s₀ + q + (pos0 - s₀) = pos0 + q by omega] using
          hbl0 (pos0 - s₀) (by omega)
      have hb1_eq : bs[pos0 + 1]'(by omega) = bs[pos0 + q + 1]'(by omega) := by
        simpa [show s₀ + (pos0 + 1 - s₀) = pos0 + 1 by omega, show s₀ + q + (pos0 + 1 - s₀) = pos0 + q + 1 by omega] using
          hbl0 (pos0 + 1 - s₀) (by omega)
      have hg0_l := hget_bs (t₀ + m) ht0m_lt 0 (hpos_sym _)
      have hg0_r := hget_bs (t₁ + m) ht1m 0 (hpos_sym _)
      rw [Nat.add_zero, List.getElem?_eq_getElem (by omega)] at hg0_l
      rw [Nat.add_zero, hpos, List.getElem?_eq_getElem (by omega)] at hg0_r
      have h0_sym : (expandSym k hk1 (z[t₀ + m]'ht0m_lt))[0]'(hpos_sym _) =
          (expandSym k hk1 (z[t₁ + m]'ht1m))[0]'(hpos_sym _) := by
        rw [← Option.some.inj hg0_l, ← Option.some.inj hg0_r, hb0_eq]
      have hsym_eq : z[t₀ + m]'ht0m_lt = z[t₁ + m]'ht1m := by
        have hss := expandWord_same_side_iff hz (t := pos0) (by omega)
        have hss_r := expandWord_same_side_iff hz (t := pos0 + q) (by omega)
        have hside_eq : ((bs[pos0]'(by omega)).1 = (bs[pos0 + 1]'(by omega)).1) ↔
            ((bs[pos0 + q]'(by omega)).1 = (bs[pos0 + q + 1]'(by omega)).1) := by rw [hb0_eq, hb1_eq]
        cases hx : z[t₀ + m]'ht0m_lt with
        | A =>
          have hsame_r := hside_eq.mp (hss.mpr ⟨t₀ + m, ht0m_lt, rfl, Or.inl hx⟩)
          cases hy : z[t₁ + m]'ht1m with
          | A => rfl
          | B => simp [hx, hy, expandSym] at h0_sym
          | beta j => simp [hx, hy, expandSym] at h0_sym
          | alpha j =>
            exfalso; rcases hss_r.mp hsame_r with ⟨p', hp', hp'_pos, hAB⟩
            have hp'_eq : p' = t₁ + m := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hmono p' (t₁ + m) hlt (by omega); omega
              · have := hmono (t₁ + m) p' hgt (by omega); omega
            subst hp'_eq; rcases hAB with hA | hA <;> (rw [hy] at hA; simp at hA)
        | B =>
          have hsame_r := hside_eq.mp (hss.mpr ⟨t₀ + m, ht0m_lt, rfl, Or.inr hx⟩)
          cases hy : z[t₁ + m]'ht1m with
          | B => rfl
          | A => simp [hx, hy, expandSym] at h0_sym
          | alpha j => simp [hx, hy, expandSym] at h0_sym
          | beta j =>
            exfalso; rcases hss_r.mp hsame_r with ⟨p', hp', hp'_pos, hAB⟩
            have hp'_eq : p' = t₁ + m := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hmono p' (t₁ + m) hlt (by omega); omega
              · have := hmono (t₁ + m) p' hgt (by omega); omega
            subst hp'_eq; rcases hAB with hA | hA <;> (rw [hy] at hA; simp at hA)
        | beta j =>
          cases hy : z[t₁ + m]'ht1m with
          | beta j' => simp [hx, hy, expandSym] at h0_sym; rw [h0_sym]
          | A => simp [hx, hy, expandSym] at h0_sym
          | alpha j' => simp [hx, hy, expandSym] at h0_sym
          | B =>
            exfalso
            have hsame_r := hss_r.mpr ⟨t₁ + m, ht1m, hpos.symm, Or.inr hy⟩
            rcases hss.mp (hside_eq.mpr hsame_r) with ⟨p', hp', hp'_pos, hAB⟩
            have hp'_eq : p' = t₀ + m := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hmono p' (t₀ + m) hlt (by omega); omega
              · have := hmono (t₀ + m) p' hgt (by omega); omega
            subst hp'_eq; rcases hAB with hA | hA <;> (rw [hx] at hA; simp at hA)
        | alpha j =>
          cases hy : z[t₁ + m]'ht1m with
          | alpha j' => simp [hx, hy, expandSym] at h0_sym; rw [h0_sym]
          | B => simp [hx, hy, expandSym] at h0_sym
          | beta j' => simp [hx, hy, expandSym] at h0_sym
          | A =>
            exfalso
            have hsame_r := hss_r.mpr ⟨t₁ + m, ht1m, hpos.symm, Or.inl hy⟩
            rcases hss.mp (hside_eq.mpr hsame_r) with ⟨p', hp', hp'_pos, hAB⟩
            have hp'_eq : p' = t₀ + m := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hmono p' (t₀ + m) hlt (by omega); omega
              · have := hmono (t₀ + m) p' hgt (by omega); omega
            subst hp'_eq; rcases hAB with hA | hA <;> (rw [hx] at hA; simp at hA)
      have hpos_next : (expandWord k hk1 (z.take (t₁ + (m + 1)))).length =
          (expandWord k hk1 (z.take (t₀ + (m + 1)))).length + q := by
        rw [show t₁ + (m + 1) = (t₁ + m) + 1 by omega, show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            hstep (t₁ + m) ht1m, hstep (t₀ + m) ht0m_lt, hsym_eq, hpos]; omega
      have ht1m1 : t₁ + (m + 1) < z.length := by
        by_contra hge
        have hlt_sq : (expandWord k hk1 (z.take (t₀ + (m + 1)))).length < s₀ + q := by
          rw [hsq0]; exact hmono (t₀ + (m + 1)) t₁ (by omega) (by omega)
        have hlast : (expandWord k hk1 (z.take (t₁ + (m + 1)))).length = bs.length := by
          rw [List.take_of_length_le (by omega)]
        omega
      have htk_next : (z.drop t₀).take (m + 1) = (z.drop t₁).take (m + 1) := by
        rw [List.take_succ_eq_append_getElem (by simp; omega),
            List.take_succ_eq_append_getElem (by simp; omega),
            htk, List.getElem_drop, List.getElem_drop, hsym_eq]
      exact ⟨ht1m1, htk_next, hpos_next⟩
  rcases hind (t₁ - t₀ - 1) (le_refl _) with ⟨ht2_lt, htk_all, hpos_all⟩
  rw [show t₀ + (t₁ - t₀ - 1) = t₁ - 1 by omega] at hpos_all
  refine ⟨by omega, htk_all, hpos_all, ?_⟩
  set pL := t₁ - 1
  set pR := t₁ + (t₁ - t₀ - 1)
  set posL := (expandWord k hk1 (z.take pL)).length
  have hposL_ge : s₀ ≤ posL := by
    rw [hs0]; rcases eq_or_lt_of_le (show t₀ ≤ pL by omega) with he | hlt
    · rw [he]
    · exact (hmono _ _ hlt (by omega)).le
  have hstepL : s₀ + q = posL + (expandSym k hk1 (z[pL]'(by omega))).length := by
    have hs := hstep pL (by omega)
    rw [show pL + 1 = t₁ by omega, ← hsq0] at hs
    exact hs
  have hposL_lt : posL < s₀ + q := by have := hpos_sym (z[pL]'(by omega)); omega
  have hb0_eq : bs[posL]'(by omega) = bs[posL + q]'(by omega) := by
    have := hbl0 (posL - s₀) (by omega)
    simpa [show s₀ + (posL - s₀) = posL by omega, show s₀ + q + (posL - s₀) = posL + q by omega] using this
  have hg0_l := hget_bs pL (by omega) 0 (hpos_sym _)
  have hg0_r := hget_bs pR ht2_lt 0 (hpos_sym _)
  rw [Nat.add_zero, List.getElem?_eq_getElem (by omega)] at hg0_l
  rw [Nat.add_zero, hpos_all, List.getElem?_eq_getElem (by omega)] at hg0_r
  have h0_sym : (expandSym k hk1 (z[pL]'(by omega)))[0]'(hpos_sym _) =
      (expandSym k hk1 (z[pR]'ht2_lt))[0]'(hpos_sym _) := by
    rw [← Option.some.inj hg0_l, ← Option.some.inj hg0_r, hb0_eq]
  cases hx : z[pL]'(by omega) with
  | A =>
    have hlen2 : (expandSym k hk1 (z[pL]'(by omega))).length = 2 := by rw [hx]; rfl
    have hb1_eq : bs[posL + 1]'(by omega) = bs[posL + q + 1]'(by omega) := by
      have := hbl0 (posL + 1 - s₀) (by omega)
      simpa [show s₀ + (posL + 1 - s₀) = posL + 1 by omega, show s₀ + q + (posL + 1 - s₀) = posL + q + 1 by omega] using this
    have hsame_r : (bs[posL + q]'(by omega)).1 = (bs[posL + q + 1]'(by omega)).1 := by
      rw [← hb0_eq, ← hb1_eq]; exact (expandWord_same_side_iff hz (t := posL) (by omega)).mpr ⟨pL, by omega, rfl, Or.inl hx⟩
    cases hy : z[pR]'ht2_lt with
    | A => left; rfl
    | B => simp [hx, hy, expandSym] at h0_sym
    | beta j => simp [hx, hy, expandSym] at h0_sym
    | alpha j =>
      exfalso; rcases (expandWord_same_side_iff hz (t := posL + q) (by omega)).mp hsame_r with ⟨p', hp', hp'_pos, hAB⟩
      have hp'_eq : p' = pR := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono p' pR hlt (by omega); omega
        · have := hmono pR p' hgt (by omega); omega
      subst hp'_eq; rcases hAB with hA | hA <;> (rw [hy] at hA; simp at hA)
  | B =>
    have hlen2 : (expandSym k hk1 (z[pL]'(by omega))).length = 2 := by rw [hx]; rfl
    have hb1_eq : bs[posL + 1]'(by omega) = bs[posL + q + 1]'(by omega) := by
      have := hbl0 (posL + 1 - s₀) (by omega)
      simpa [show s₀ + (posL + 1 - s₀) = posL + 1 by omega, show s₀ + q + (posL + 1 - s₀) = posL + q + 1 by omega] using this
    have hsame_r : (bs[posL + q]'(by omega)).1 = (bs[posL + q + 1]'(by omega)).1 := by
      rw [← hb0_eq, ← hb1_eq]; exact (expandWord_same_side_iff hz (t := posL) (by omega)).mpr ⟨pL, by omega, rfl, Or.inr hx⟩
    cases hy : z[pR]'ht2_lt with
    | B => left; rfl
    | A => simp [hx, hy, expandSym] at h0_sym
    | alpha j => simp [hx, hy, expandSym] at h0_sym
    | beta j =>
      exfalso; rcases (expandWord_same_side_iff hz (t := posL + q) (by omega)).mp hsame_r with ⟨p', hp', hp'_pos, hAB⟩
      have hp'_eq : p' = pR := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono p' pR hlt (by omega); omega
        · have := hmono pR p' hgt (by omega); omega
      subst hp'_eq; rcases hAB with hA | hA <;> (rw [hy] at hA; simp at hA)
  | alpha j =>
    cases hy : z[pR]'ht2_lt with
    | alpha j' => left; simp [hx, hy, expandSym] at h0_sym; rw [h0_sym]
    | B => simp [hx, hy, expandSym] at h0_sym
    | beta j' => simp [hx, hy, expandSym] at h0_sym
    | A => right; left; simp [hx, hy, expandSym] at h0_sym; exact ⟨congrArg Sym.alpha h0_sym, rfl⟩
  | beta j =>
    cases hy : z[pR]'ht2_lt with
    | beta j' => left; simp [hx, hy, expandSym] at h0_sym; rw [h0_sym]
    | A => simp [hx, hy, expandSym] at h0_sym
    | alpha j' => simp [hx, hy, expandSym] at h0_sym
    | B => right; right; simp [hx, hy, expandSym] at h0_sym; exact ⟨congrArg Sym.beta h0_sym, rfl⟩

/-- **Universal Block-Square Period Lower Bound:** Every full block square
    `bs[s₀ .. s₀ + q) = bs[s₀ + q .. s₀ + 2 * q)` (`q ≥ 2`) in `bs = expandWord k hk (sigmaIter k hk T [.A])`
    has byte period `blockPos r bs (s₀ + q) - blockPos r bs s₀ ≥ Lval r (2 * r + 1 + 2 * r)`. -/
lemma block_square_period_ge {r T s₀ q : ℕ} (hr : 2 ≤ r) (hq2 : 2 ≤ q)
    (hbound : s₀ + 2 * q ≤ (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (hbl : ∀ j (hj : j < q),
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s₀ + j]'(by omega) =
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s₀ + q + j]'(by omega)) :
    Lval r (2 * r + 1 + 2 * r) ≤
      blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s₀ + q) -
      blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) s₀ := by
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set bs := expandWord k hk1 z
  have hz_len : (sigmaIter (2 * r + 1) (by omega) T [.A]).length = z.length := rfl
  have hbd_bs : s₀ + 2 * q ≤ bs.length := hbound
  have hlen_bs : (expandWord k hk1 z).length = bs.length := rfl
  change ∀ j (hj : j < q), bs[s₀ + j]'(by omega) = bs[s₀ + q + j]'(by omega) at hbl
  have hbl0 : bs[s₀]'(by omega) = bs[s₀ + q]'(by omega) := by simpa using hbl 0 (by omega)
  have hz : ValidZ k hk1 z := validZ_sigmaIter T (validZ_singleton_A k hk1)
  have hbp_exp : ∀ t, blockPos r bs (expandWord k hk1 (z.take t)).length = (piWord r (z.take t)).length := by
    intro t; unfold blockPos
    have hpre : expandWord k hk1 (z.take t) <+: bs := by
      refine ⟨expandWord k hk1 (z.drop t), ?_⟩; rw [← expandWord_append, List.take_append_drop]
    rcases hpre with ⟨rest, hrest⟩
    have htk : bs.take (expandWord k hk1 (z.take t)).length = expandWord k hk1 (z.take t) := by
      conv_lhs => rw [← hrest, List.take_left]
    rw [htk, ← piWord_eq_renderBlocks]
  have hstep_exp : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  have hpos_sym : ∀ x : Sym k, 0 < (expandSym k hk1 x).length := by intro x; cases x <;> simp [expandSym]
  have hmono_exp : ∀ a b, a < b → b ≤ z.length →
      (expandWord k hk1 (z.take a)).length < (expandWord k hk1 (z.take b)).length := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      have hs := hstep_exp m (by omega); have hp := hpos_sym (z[m]'(by omega))
      by_cases ham : a = m
      · subst ham; omega
      · exact (ih (by omega) (by omega)).trans (by omega)
  -- Helper for aligned `(t₀, t₁, sb)`:
  have haligned : ∀ (t₀ t₁ sb : ℕ), t₀ < t₁ → t₁ < z.length →
      sb = (expandWord k hk1 (z.take t₀)).length →
      sb + q = (expandWord k hk1 (z.take t₁)).length →
      (hbdb : sb + 2 * q ≤ bs.length) →
      (∀ j (hj : j < q), bs[sb + j]'(by omega) = bs[sb + q + j]'(by omega)) →
      Lval r (2 * r + 1 + 2 * r) ≤ blockPos r bs (sb + q) - blockPos r bs sb := by
    intro t₀ t₁ sb ht01 ht1 hsb hsqb hbdb hblb
    rcases expandWord_block_square_lift (hk := hk2) hz ht01 ht1 hq2 hsb hsqb hbdb hblb with
      ⟨ht2_le, htk_m1, _, hlast_cases⟩
    have hdiff : blockPos r bs (sb + q) - blockPos r bs sb = (piWord r ((z.drop t₀).take (t₁ - t₀))).length := by
      rw [hsqb, hsb, hbp_exp t₀, hbp_exp t₁]
      have hsp : z.take t₁ = z.take t₀ ++ (z.drop t₀).take (t₁ - t₀) := by
        rw [← List.take_add, show t₀ + (t₁ - t₀) = t₁ by omega]
      rw [hsp, piWord_append, List.length_append]; omega
    rw [hdiff]
    rcases hlast_cases with hlast_eq | ⟨hal, hA⟩ | ⟨hbe, hB⟩
    · have hsq_z : (z.drop t₀).take (t₁ - t₀) = (z.drop (t₀ + (t₁ - t₀))).take (t₁ - t₀) := by
        rw [show t₀ + (t₁ - t₀) = t₁ by omega]
        have hlen1 : t₁ - t₀ = (t₁ - t₀ - 1) + 1 := by omega
        conv_lhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
        conv_rhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
        rw [htk_m1]; congr 2
        simp only [List.getElem_drop, show t₀ + (t₁ - t₀ - 1) = t₁ - 1 by omega]
        exact hlast_eq
      exact (Lval_mono hr (show 2 * r + 1 + 2 * r ≤ 2 * (2 * r + 1) by omega)).trans
        (symbolic_square_period_ge hr (by omega) (by omega) hsq_z)
    · have hdist := (dist_AB_to_top_alpha_beta_ge hr (T := T) (p₀ := t₁ + (t₁ - t₀ - 1)) (p₁ := t₁ - 1)
        (by omega) (by omega) (Or.inl ⟨hA, hal⟩)).2 (by omega)
      change Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop (t₁ - 1)).take (t₁ + (t₁ - t₀ - 1) - (t₁ - 1)))).length at hdist
      have hlen_same : (piWord r ((z.drop (t₁ - 1)).take (t₁ + (t₁ - t₀ - 1) - (t₁ - 1)))).length =
          (piWord r ((z.drop t₀).take (t₁ - t₀))).length := by
        rw [show t₁ + (t₁ - t₀ - 1) - (t₁ - 1) = (t₁ - t₀ - 1) + 1 by omega]
        have h1 : (z.drop (t₁ - 1)).take ((t₁ - t₀ - 1) + 1) = z[t₁ - 1]'(by omega) :: (z.drop t₁).take (t₁ - t₀ - 1) := by
          rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, show t₁ - 1 + 1 = t₁ by omega]
        have h2 : (z.drop t₀).take (t₁ - t₀) = (z.drop t₀).take (t₁ - t₀ - 1) ++ [z[t₁ - 1]'(by omega)] := by
          conv_lhs => rw [show t₁ - t₀ = (t₁ - t₀ - 1) + 1 by omega]
          rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
          simp [show t₀ + (t₁ - t₀ - 1) = t₁ - 1 by omega]
        rw [h1, h2, htk_m1]; simp [piWord, List.flatMap_append, List.length_append]; omega
      omega
    · have hdist := (dist_AB_to_top_alpha_beta_ge hr (T := T) (p₀ := t₁ + (t₁ - t₀ - 1)) (p₁ := t₁ - 1)
        (by omega) (by omega) (Or.inr ⟨hB, hbe⟩)).2 (by omega)
      change Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop (t₁ - 1)).take (t₁ + (t₁ - t₀ - 1) - (t₁ - 1)))).length at hdist
      have hlen_same : (piWord r ((z.drop (t₁ - 1)).take (t₁ + (t₁ - t₀ - 1) - (t₁ - 1)))).length =
          (piWord r ((z.drop t₀).take (t₁ - t₀))).length := by
        rw [show t₁ + (t₁ - t₀ - 1) - (t₁ - 1) = (t₁ - t₀ - 1) + 1 by omega]
        have h1 : (z.drop (t₁ - 1)).take ((t₁ - t₀ - 1) + 1) = z[t₁ - 1]'(by omega) :: (z.drop t₁).take (t₁ - t₀ - 1) := by
          rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, show t₁ - 1 + 1 = t₁ by omega]
        have h2 : (z.drop t₀).take (t₁ - t₀) = (z.drop t₀).take (t₁ - t₀ - 1) ++ [z[t₁ - 1]'(by omega)] := by
          conv_lhs => rw [show t₁ - t₀ = (t₁ - t₀ - 1) + 1 by omega]
          rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
          simp [show t₀ + (t₁ - t₀ - 1) = t₁ - 1 by omega]
        rw [h1, h2, htk_m1]; simp [piWord, List.flatMap_append, List.length_append]; omega
      omega
  rcases expandWord_locate z (show s₀ < bs.length by omega) with ⟨p₀, hp₀, d₀, hd₀, hs₀_eq, hgs₀⟩
  rcases expandWord_locate z (show s₀ + q < bs.length by omega) with ⟨p₁, hp₁, d₁, hd₁, hsq₀_eq, hgsq₀⟩
  have hp01 : p₀ < p₁ := by
    by_contra hge
    by_cases heq' : p₀ = p₁
    · subst heq'
      have hlen2 : (expandSym k hk1 (z[p₀]'hp₀)).length ≤ 2 := by cases z[p₀]'hp₀ <;> simp [expandSym]
      omega
    · have hle1 : (expandWord k hk1 (z.take (p₁ + 1))).length ≤ (expandWord k hk1 (z.take p₀)).length := by
        rcases eq_or_lt_of_le (show p₁ + 1 ≤ p₀ by omega) with he | hlt
        · rw [he]
        · exact (hmono_exp (p₁ + 1) p₀ hlt (by omega)).le
      have hs := hstep_exp p₁ hp₁; omega
  have hbs_eq : (expandSym k hk1 (z[p₀]'hp₀))[d₀]'hd₀ = (expandSym k hk1 (z[p₁]'hp₁))[d₁]'hd₁ := by
    rw [List.getElem?_eq_getElem (by omega)] at hgs₀ hgsq₀
    rw [← Option.some.inj hgs₀, ← Option.some.inj hgsq₀, hbl0]
  by_cases hd0 : d₀ = 0
  · by_cases hd1 : d₁ = 0
    · exact haligned p₀ p₁ s₀ hp01 hp₁ (by omega) (by omega) hbd_bs hbl
    · -- `d₀ = 0, d₁ = 1` → `z[p₁] ∈ {A, B}`, `z[p₀] = alpha(2r)` or `beta(2r)`!
      have hd1_eq : d₁ = 1 := by cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ <;> omega
      subst hd0 hd1_eq
      have hcase : (z[p₁]'hp₁ = .A ∧ z[p₀]'hp₀ = .alpha ⟨2 * r, by omega⟩) ∨
          (z[p₁]'hp₁ = .B ∧ z[p₀]'hp₀ = .beta ⟨2 * r, by omega⟩) := by
        cases hx : z[p₁]'hp₁ with
        | beta j => simp [hx, expandSym] at hd₁
        | alpha j => simp [hx, expandSym] at hd₁
        | A =>
          cases hy : z[p₀]'hp₀ with
          | B => simp [hx, hy, expandSym] at hbs_eq
          | beta j => simp [hx, hy, expandSym] at hbs_eq
          | alpha j => left; simp [hx, hy, expandSym] at hbs_eq; exact ⟨rfl, congrArg Sym.alpha hbs_eq⟩
          | A =>
            exfalso
            have hsame0 : (bs[s₀]'(by omega)).1 = (bs[s₀ + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inl hy⟩
            have hsame_q : (bs[s₀ + q]'(by omega)).1 = (bs[s₀ + q + 1]'(by omega)).1 := by
              rw [← hbl0, ← hbl 1 (by omega)]; exact hsame0
            have hsame_prev : (bs[s₀ + q - 1]'(by omega)).1 = (bs[s₀ + q - 1 + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inl hx⟩
            exact (expandWord_same_side_props hz).2.1 (s₀ + q - 1) (by omega)
              ⟨hsame_prev, by simpa [show s₀ + q - 1 + 1 = s₀ + q by omega, show s₀ + q - 1 + 2 = s₀ + q + 1 by omega] using hsame_q⟩
        | B =>
          cases hy : z[p₀]'hp₀ with
          | A => simp [hx, hy, expandSym] at hbs_eq
          | alpha j => simp [hx, hy, expandSym] at hbs_eq
          | beta j => right; simp [hx, hy, expandSym] at hbs_eq; exact ⟨rfl, congrArg Sym.beta hbs_eq⟩
          | B =>
            exfalso
            have hsame0 : (bs[s₀]'(by omega)).1 = (bs[s₀ + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inr hy⟩
            have hsame_q : (bs[s₀ + q]'(by omega)).1 = (bs[s₀ + q + 1]'(by omega)).1 := by
              rw [← hbl0, ← hbl 1 (by omega)]; exact hsame0
            have hsame_prev : (bs[s₀ + q - 1]'(by omega)).1 = (bs[s₀ + q - 1 + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inr hx⟩
            exact (expandWord_same_side_props hz).2.1 (s₀ + q - 1) (by omega)
              ⟨hsame_prev, by simpa [show s₀ + q - 1 + 1 = s₀ + q by omega, show s₀ + q - 1 + 2 = s₀ + q + 1 by omega] using hsame_q⟩
      have hdist := (dist_AB_to_top_alpha_beta_ge hr (T := T) (p₀ := p₁) (p₁ := p₀) hp₁ hp₀ hcase).2 hp01
      change Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop p₀).take (p₁ - p₀))).length at hdist
      have hle_bp : (piWord r ((z.drop p₀).take (p₁ - p₀))).length ≤ blockPos r bs (s₀ + q) - blockPos r bs s₀ := by
        have h1 : blockPos r bs (s₀ + q - 1) - blockPos r bs s₀ = (piWord r ((z.drop p₀).take (p₁ - p₀))).length := by
          rw [show s₀ + q - 1 = (expandWord k hk1 (z.take p₁)).length by omega,
              show s₀ = (expandWord k hk1 (z.take p₀)).length by omega,
              hbp_exp p₀, hbp_exp p₁]
          have hsp : z.take p₁ = z.take p₀ ++ (z.drop p₀).take (p₁ - p₀) := by
            rw [← List.take_add, show p₀ + (p₁ - p₀) = p₁ by omega]
          rw [hsp, piWord_append, List.length_append]; omega
        have hlt := blockPos_strictMono hr bs (t₁ := s₀ + q - 1) (t₂ := s₀ + q) (by omega) (by omega)
        omega
      omega
  · have hd0_eq : d₀ = 1 := by cases hx : z[p₀]'hp₀ <;> simp [hx, expandSym] at hd₀ <;> omega
    subst hd0_eq
    by_cases hd1 : d₁ = 0
    · subst hd1
      have hcase : (z[p₀]'hp₀ = .A ∧ z[p₁]'hp₁ = .alpha ⟨2 * r, by omega⟩) ∨
          (z[p₀]'hp₀ = .B ∧ z[p₁]'hp₁ = .beta ⟨2 * r, by omega⟩) := by
        cases hx : z[p₀]'hp₀ with
        | beta j => simp [hx, expandSym] at hd₀
        | alpha j => simp [hx, expandSym] at hd₀
        | A =>
          cases hy : z[p₁]'hp₁ with
          | B => simp [hx, hy, expandSym] at hbs_eq
          | beta j => simp [hx, hy, expandSym] at hbs_eq
          | alpha j => left; simp [hx, hy, expandSym] at hbs_eq; exact ⟨rfl, congrArg Sym.alpha hbs_eq.symm⟩
          | A =>
            exfalso
            have hsame_q : (bs[s₀ + q]'(by omega)).1 = (bs[s₀ + q + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ + q) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inl hy⟩
            have hsame0 : (bs[s₀]'(by omega)).1 = (bs[s₀ + 1]'(by omega)).1 := by
              rw [hbl0, hbl 1 (by omega)]; exact hsame_q
            have hsame_prev : (bs[s₀ - 1]'(by omega)).1 = (bs[s₀ - 1 + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ - 1) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inl hx⟩
            exact (expandWord_same_side_props hz).2.1 (s₀ - 1) (by omega)
              ⟨hsame_prev, by simpa [show s₀ - 1 + 1 = s₀ by omega, show s₀ - 1 + 2 = s₀ + 1 by omega] using hsame0⟩
        | B =>
          cases hy : z[p₁]'hp₁ with
          | A => simp [hx, hy, expandSym] at hbs_eq
          | alpha j => simp [hx, hy, expandSym] at hbs_eq
          | beta j => right; simp [hx, hy, expandSym] at hbs_eq; exact ⟨rfl, congrArg Sym.beta hbs_eq.symm⟩
          | B =>
            exfalso
            have hsame_q : (bs[s₀ + q]'(by omega)).1 = (bs[s₀ + q + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ + q) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inr hy⟩
            have hsame0 : (bs[s₀]'(by omega)).1 = (bs[s₀ + 1]'(by omega)).1 := by
              rw [hbl0, hbl 1 (by omega)]; exact hsame_q
            have hsame_prev : (bs[s₀ - 1]'(by omega)).1 = (bs[s₀ - 1 + 1]'(by omega)).1 :=
              (expandWord_same_side_iff hz (t := s₀ - 1) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inr hx⟩
            exact (expandWord_same_side_props hz).2.1 (s₀ - 1) (by omega)
              ⟨hsame_prev, by simpa [show s₀ - 1 + 1 = s₀ by omega, show s₀ - 1 + 2 = s₀ + 1 by omega] using hsame0⟩
      have hdist := (dist_AB_to_top_alpha_beta_ge hr (T := T) (p₀ := p₀) (p₁ := p₁) hp₀ hp₁ hcase).1 hp01
      -- Wait: `blockPos (s₀ + q) - blockPos s₀ = blockPos (expPos p₁) - blockPos (expPos p₀ + 1)`
      -- `= |piWord z[p₀ .. p₁)| - (2 + |Ptop r|)`!
      -- Does `z[p₀ + 1 .. p₁)` STILL contain `w = sigmaIter (2r) [.B]` (or `[.A]`)?!
      -- YES! Because `p₀ < p₁ - w.length`, so `w <:+ z[p₀ + 1 .. p₁)`, so `blockPos (s₀ + q) - blockPos (s₀ + 1)` ALREADY ≥ `Lval r (k + 2 * r)`!
      have hp01_next : p₀ + 1 < p₁ := by
        by_contra hge
        have hp1_eq : p₁ = p₀ + 1 := by omega
        subst hp1_eq
        rcases hcase with ⟨hA, hal⟩ | ⟨hB, hbe⟩
        · have hfl := (hz.alpha_flank (p₀ + 1) ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hal])).2.1
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hp₀, hA] at hfl; simp at hfl
        · have hfl := (hz.beta_flank (p₀ + 1) ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hbe])).2.1
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hp₀, hB] at hfl; simp at hfl
      have hstep0 : s₀ + 1 = (expandWord k hk1 (z.take (p₀ + 1))).length := by
        rw [hstep_exp p₀ hp₀]; rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩ <;> simp [hA, expandSym, hs₀_eq]
      -- `w` lies strictly after `p₀` (hence inside `z[p₀ + 1 .. p₁)`), so `(piWord (z.drop (p₀ + 1)).take (p₁ - (p₀ + 1))).length ≥ Lval r (k + 2*r)`!
      have hpi_inner : Lval r (2 * r + 1 + 2 * r) ≤ (piWord r ((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1)))).length := by
        have hfl := sigmaIter_A_flanking k hk1 T
        have hQlt := (sigmaIter_A_Q_level_lt k hk1 (j := 2 * r) (by omega)).1
        rcases hcase with ⟨hA, hal⟩ | ⟨hB, hbe⟩
        · rcases hfl.2 p₁ ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hal]) with ⟨hw_le, hleft, _⟩
          set w := sigmaIter k hk1 (2 * r) [.B]
          change (z.drop (p₁ - w.length)).take w.length = w at hleft
          have hA_not_w : Sym.A ∉ w := by
            intro hmem
            have hw_f : w = (sigmaIter k hk1 (2 * r) [.A]).map flipSym := by rw [← sigmaIter_map_flip]; rfl
            rw [hw_f, List.mem_map] at hmem; rcases hmem with ⟨y, hy_mem, hy_eq⟩
            have hyB : y = .B := by cases y <;> simp [flipSym] at hy_eq; rfl
            exact hQlt (hyB ▸ hy_mem)
          have hp₀_lt : p₀ < p₁ - w.length := by
            by_contra hge
            have hidx : p₀ - (p₁ - w.length) < w.length := by omega
            have hget : w[p₀ - (p₁ - w.length)]'hidx = .A := by
              have hget_w : ((z.drop (p₁ - w.length)).take w.length)[p₀ - (p₁ - w.length)]? = some .A := by
                rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
                    show p₁ - w.length + (p₀ - (p₁ - w.length)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hA]
              rw [hleft] at hget_w
              exact getElem_of_getElem?_eq_some hidx hget_w
            exact hA_not_w (hget ▸ List.getElem_mem hidx)
          have hw_sub : w <:+ (z.drop (p₀ + 1)).take (p₁ - (p₀ + 1)) := by
            refine ⟨((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1))).take (p₁ - w.length - (p₀ + 1)), ?_⟩
            have hdp : ((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1))).drop (p₁ - w.length - (p₀ + 1)) = w := by
              rw [List.drop_take, List.drop_drop, show p₀ + 1 + (p₁ - w.length - (p₀ + 1)) = p₁ - w.length by omega,
                  show p₁ - (p₀ + 1) - (p₁ - w.length - (p₀ + 1)) = w.length by omega, hleft]
            conv_lhs => arg 2; rw [← hdp]
            exact List.take_append_drop _ _
          rcases hw_sub with ⟨pref, hpref⟩
          rw [← hpref, piWord_append, List.length_append, piWord_sigmaIter_B_length]; omega
        · rcases hfl.1 p₁ ⟨2 * r, by omega⟩ (by rw [List.getElem?_eq_getElem hp₁, hbe]) with ⟨hw_le, hleft, _⟩
          set w := sigmaIter k hk1 (2 * r) [.A]
          change (z.drop (p₁ - w.length)).take w.length = w at hleft
          have hp₀_lt : p₀ < p₁ - w.length := by
            by_contra hge
            have hidx : p₀ - (p₁ - w.length) < w.length := by omega
            have hget : w[p₀ - (p₁ - w.length)]'hidx = .B := by
              have hget_w : ((z.drop (p₁ - w.length)).take w.length)[p₀ - (p₁ - w.length)]? = some .B := by
                rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
                    show p₁ - w.length + (p₀ - (p₁ - w.length)) = p₀ by omega, List.getElem?_eq_getElem hp₀, hB]
              rw [hleft] at hget_w
              exact getElem_of_getElem?_eq_some hidx hget_w
            exact hQlt (hget ▸ List.getElem_mem hidx)
          have hw_sub : w <:+ (z.drop (p₀ + 1)).take (p₁ - (p₀ + 1)) := by
            refine ⟨((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1))).take (p₁ - w.length - (p₀ + 1)), ?_⟩
            have hdp : ((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1))).drop (p₁ - w.length - (p₀ + 1)) = w := by
              rw [List.drop_take, List.drop_drop, show p₀ + 1 + (p₁ - w.length - (p₀ + 1)) = p₁ - w.length by omega,
                  show p₁ - (p₀ + 1) - (p₁ - w.length - (p₀ + 1)) = w.length by omega, hleft]
            conv_lhs => arg 2; rw [← hdp]
            exact List.take_append_drop _ _
          rcases hw_sub with ⟨pref, hpref⟩
          rw [← hpref, piWord_append, List.length_append, piWord_sigmaIter_A_length]; omega
      have hbp_inner : blockPos r bs (s₀ + q) - blockPos r bs (s₀ + 1) =
          (piWord r ((z.drop (p₀ + 1)).take (p₁ - (p₀ + 1)))).length := by
        rw [hstep0, show s₀ + q = (expandWord k hk1 (z.take p₁)).length by omega, hbp_exp (p₀ + 1), hbp_exp p₁]
        have hsp : z.take p₁ = z.take (p₀ + 1) ++ (z.drop (p₀ + 1)).take (p₁ - (p₀ + 1)) := by
          rw [← List.take_add, show p₀ + 1 + (p₁ - (p₀ + 1)) = p₁ by omega]
        rw [hsp, piWord_append, List.length_append]; omega
      have hlt_s := blockPos_strictMono hr bs (t₁ := s₀) (t₂ := s₀ + 1) (by omega) (by omega)
      omega
    · -- `d₀ = 1, d₁ = 1` → shift left by 1 to `s₀ - 1` (`d = 0, d = 0`) with identical period!
      have hd1_eq : d₁ = 1 := by cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ <;> omega
      subst hd1_eq
      have hprev_eq : bs[s₀ - 1]'(by omega) = bs[s₀ + q - 1]'(by omega) := by
        have h1 : bs[s₀ - 1]'(by omega) = bs[s₀]'(by omega) := by
          have hAB : z[p₀]'hp₀ = .A ∨ z[p₀]'hp₀ = .B := by
            cases hx : z[p₀]'hp₀ with
            | A => exact Or.inl rfl
            | B => exact Or.inr rfl
            | beta j => simp [hx, expandSym] at hd₀
            | alpha j => simp [hx, expandSym] at hd₀
          have hss := (expandWord_same_side_iff hz (t := s₀ - 1) (by omega)).mpr ⟨p₀, hp₀, by omega, hAB⟩
          have := (expandWord_same_side_props hz).1 (s₀ - 1) (by omega) hss
          simpa [show s₀ - 1 + 1 = s₀ by omega] using this.1
        have h2 : bs[s₀ + q - 1]'(by omega) = bs[s₀ + q]'(by omega) := by
          have hAB : z[p₁]'hp₁ = .A ∨ z[p₁]'hp₁ = .B := by
            cases hx : z[p₁]'hp₁ with
            | A => exact Or.inl rfl
            | B => exact Or.inr rfl
            | beta j => simp [hx, expandSym] at hd₁
            | alpha j => simp [hx, expandSym] at hd₁
          have hss := (expandWord_same_side_iff hz (t := s₀ + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, hAB⟩
          have := (expandWord_same_side_props hz).1 (s₀ + q - 1) (by omega) hss
          simpa [show s₀ + q - 1 + 1 = s₀ + q by omega] using this.1
        rw [h1, h2, hbl0]
      have hbl_prev : ∀ j (hj : j < q), bs[s₀ - 1 + j]'(by omega) = bs[s₀ - 1 + q + j]'(by omega) := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa [show s₀ - 1 + q = s₀ + q - 1 by omega] using hprev_eq
        · simpa [show s₀ - 1 + j = s₀ + (j - 1) by omega, show s₀ - 1 + q + j = s₀ + q + (j - 1) by omega] using
            hbl (j - 1) (by omega)
      have hbp_same : blockPos r bs (s₀ - 1 + q) - blockPos r bs (s₀ - 1) =
          blockPos r bs (s₀ + q) - blockPos r bs s₀ := by
        have h1 := blockPos_succ r (bs := bs) (t := s₀ - 1) (by omega)
        have h2 := blockPos_succ r (bs := bs) (t := s₀ + q - 1) (by omega)
        rw [show s₀ - 1 + 1 = s₀ by omega] at h1
        rw [show s₀ + q - 1 + 1 = s₀ + q by omega, ← hprev_eq] at h2
        rw [show s₀ - 1 + q = s₀ + q - 1 by omega]
        omega
      rw [← hbp_same]
      exact haligned p₀ p₁ (s₀ - 1) hp01 hp₁ (by omega) (by omega) (by omega) hbl_prev

/-- Helper for `F_avoidsExpGt_case2B`: if `¬ (d₀ = 0 ∧ d₁ = 0)` and `¬ (d₀ = 1 ∧ d₁ = 1)`
    with matching sides at `s` and `s + q`, then `l_L = 0` (`blockPos r bs s - pre.length = 0`). -/
lemma F_avoidsExpGt_case2B_hlL0 {k : ℕ} {hk : 2 ≤ k} {z : List (Sym k)} (hz : ValidZ k (by omega) z)
    {s q p₀ p₁ d₀ d₁ : ℕ} (hq2 : 2 ≤ q) (hs_lt : s + q < (expandWord k (by omega) z).length)
    (hp₀ : p₀ < z.length) (hp₁ : p₁ < z.length)
    (hd₀ : d₀ < (expandSym k (by omega) (z[p₀]'hp₀)).length)
    (hd₁ : d₁ < (expandSym k (by omega) (z[p₁]'hp₁)).length)
    (hs_eq : s = (expandWord k (by omega) (z.take p₀)).length + d₀)
    (hsq_eq : s + q = (expandWord k (by omega) (z.take p₁)).length + d₁)
    (hblk0 : (expandWord k (by omega) z)[s]'(by omega) = (expandWord k (by omega) z)[s + q]'hs_lt)
    (hd01 : ¬ (d₀ = 0 ∧ d₁ = 0)) (hnotboth : ¬ (d₀ = 1 ∧ d₁ = 1))
    {l_L : ℕ}
    (hlL_side : 1 ≤ l_L → ∃ (hs1 : 1 ≤ s),
      ((expandWord k (by omega) z)[s - 1]'(by omega)).1 =
      ((expandWord k (by omega) z)[s + q - 1]'(by omega)).1) :
    l_L = 0 := by
  have hk1 : 1 ≤ k := by omega
  set bs := expandWord k hk1 z
  have hstep_exp : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  have hmono : ∀ a b, a < b → b ≤ z.length →
      (expandWord k hk1 (z.take a)).length < (expandWord k hk1 (z.take b)).length := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ t ih =>
      have hs := hstep_exp t (by omega)
      have hp : 0 < (expandSym k hk1 (z[t]'(by omega))).length := by cases z[t]'(by omega) <;> simp [expandSym]
      by_cases hat : a = t
      · subst hat; omega
      · exact (ih (by omega) (by omega)).trans (by omega)
  by_contra hpos
  rcases hlL_side (by omega) with ⟨hs1, hside_prev⟩
  have hsame_iff0 := expandWord_same_side_iff hz (t := s - 1) (by omega)
  have hsame_iff1 := expandWord_same_side_iff hz (t := s + q - 1) (by omega)
  have heq_side_cur : (bs[s]'(by omega)).1 = (bs[s + q]'hs_lt).1 := by rw [hblk0]
  have hiff_prev : ((bs[s - 1]'(by omega)).1 = (bs[s]'(by omega)).1) ↔
      ((bs[s + q - 1]'(by omega)).1 = (bs[s + q]'hs_lt).1) := by rw [hside_prev, heq_side_cur]
  by_cases hd0 : d₀ = 0
  · have hd1_ne0 : d₁ ≠ 0 := fun h => hd01 ⟨hd0, h⟩
    have hd1_eq : d₁ = 1 := by cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ <;> omega
    have hAB1 : z[p₁]'hp₁ = .A ∨ z[p₁]'hp₁ = .B := by
      cases hx : z[p₁]'hp₁ with
      | A => exact Or.inl rfl
      | B => exact Or.inr rfl
      | beta _ => simp [hx, expandSym] at hd₁; omega
      | alpha _ => simp [hx, expandSym] at hd₁; omega
    have hsame1 : (bs[s + q - 1]'(by omega)).1 = (bs[s + q]'hs_lt).1 := by
      simpa [show s + q - 1 + 1 = s + q by omega] using hsame_iff1.mpr ⟨p₁, hp₁, by omega, hAB1⟩
    rcases hsame_iff0.mp (by simpa [show s - 1 + 1 = s by omega] using hiff_prev.mpr hsame1) with
      ⟨p', hp', hp'_pos, hAB'⟩
    have hstep' : (expandWord k hk1 (z.take (p' + 1))).length = s + 1 := by
      rw [hstep_exp p' hp']; rcases hAB' with hA | hA <;> (simp [hA, expandSym, ← hp'_pos]; omega)
    have hs_eq0 : s = (expandWord k hk1 (z.take p₀)).length := by omega
    have hp'_lt : p' < p₀ := by
      by_contra hge
      rcases eq_or_lt_of_le (show p₀ ≤ p' by omega) with rfl | hlt
      · omega
      · have := hmono p₀ p' hlt (by omega); omega
    have hle' : (expandWord k hk1 (z.take (p' + 1))).length ≤ (expandWord k hk1 (z.take p₀)).length := by
      rcases eq_or_lt_of_le (show p' + 1 ≤ p₀ by omega) with he | hlt
      · rw [he]
      · exact (hmono (p' + 1) p₀ hlt (by omega)).le
    have : s + 1 ≤ s := by rw [← hstep', hs_eq0]; exact hle'
    exact Nat.not_succ_le_self s this
  · have hd0_eq : d₀ = 1 := by cases hx : z[p₀]'hp₀ <;> simp [hx, expandSym] at hd₀ <;> omega
    have hd1_eq : d₁ = 0 := by
      have hd1_le : d₁ ≤ 1 := by cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ <;> omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1_le with h | h
      · exact h
      · exact absurd ⟨hd0_eq, h⟩ hnotboth
    have hAB0 : z[p₀]'hp₀ = .A ∨ z[p₀]'hp₀ = .B := by
      cases hx : z[p₀]'hp₀ with
      | A => exact Or.inl rfl
      | B => exact Or.inr rfl
      | beta _ => simp [hx, expandSym] at hd₀; omega
      | alpha _ => simp [hx, expandSym] at hd₀; omega
    have hsame0 : (bs[s - 1]'(by omega)).1 = (bs[s]'(by omega)).1 := by
      simpa [show s - 1 + 1 = s by omega] using hsame_iff0.mpr ⟨p₀, hp₀, by omega, hAB0⟩
    rcases hsame_iff1.mp (by simpa [show s + q - 1 + 1 = s + q by omega] using hiff_prev.mp hsame0) with
      ⟨p', hp', hp'_pos, hAB'⟩
    have hstep' : (expandWord k hk1 (z.take (p' + 1))).length = s + q + 1 := by
      rw [hstep_exp p' hp']; rcases hAB' with hA | hA <;> (simp [hA, expandSym, ← hp'_pos]; omega)
    have hsq_eq0 : s + q = (expandWord k hk1 (z.take p₁)).length := by omega
    have hp'_lt : p' < p₁ := by
      by_contra hge
      rcases eq_or_lt_of_le (show p₁ ≤ p' by omega) with rfl | hlt
      · omega
      · have := hmono p₁ p' hlt (by omega); omega
    have hle' : (expandWord k hk1 (z.take (p' + 1))).length ≤ (expandWord k hk1 (z.take p₁)).length := by
      rcases eq_or_lt_of_le (show p' + 1 ≤ p₁ by omega) with he | hlt
      · rw [he]
      · exact (hmono (p' + 1) p₁ hlt (by omega)).le
    have : s + q + 1 ≤ s + q := by rw [← hstep', hsq_eq0]; exact hle'
    exact Nat.not_succ_le_self (s + q) this

/-- Helper for `F_avoidsExpGt_case2B`: when `¬ (d₀ = 0 ∧ d₁ = 0)` and `bs[s] = bs[s+q]`, `bs[s+1] = bs[s+q+1]`,
    both `s + 1` and `s + q + 1` are symbol-aligned (`expPos (p₀ + 1)` and `expPos (p₁ + 1)`). -/
lemma F_avoidsExpGt_case2B_steps {k : ℕ} {hk : 2 ≤ k} {z : List (Sym k)} (hz : ValidZ k (by omega) z)
    {s q p₀ p₁ d₀ d₁ : ℕ} (hq2 : 2 ≤ q) (hs_lt : s + q + 1 < (expandWord k (by omega) z).length)
    (hp₀ : p₀ < z.length) (hp₁ : p₁ < z.length)
    (hd₀ : d₀ < (expandSym k (by omega) (z[p₀]'hp₀)).length)
    (hd₁ : d₁ < (expandSym k (by omega) (z[p₁]'hp₁)).length)
    (hs_eq : s = (expandWord k (by omega) (z.take p₀)).length + d₀)
    (hsq_eq : s + q = (expandWord k (by omega) (z.take p₁)).length + d₁)
    (hblk0 : (expandWord k (by omega) z)[s]'(by omega) = (expandWord k (by omega) z)[s + q]'(by omega))
    (hblk1 : (expandWord k (by omega) z)[s + 1]'(by omega) = (expandWord k (by omega) z)[s + q + 1]'hs_lt)
    (hbs_eq : (expandSym k (by omega) (z[p₀]'hp₀))[d₀]'hd₀ = (expandSym k (by omega) (z[p₁]'hp₁))[d₁]'hd₁)
    (hd01 : ¬ (d₀ = 0 ∧ d₁ = 0)) :
    s + 1 = (expandWord k (by omega) (z.take (p₀ + 1))).length ∧
    s + q + 1 = (expandWord k (by omega) (z.take (p₁ + 1))).length := by
  have hk1 : 1 ≤ k := by omega
  set bs := expandWord k hk1 z
  have hstep_exp : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  constructor
  · rw [hstep_exp p₀ hp₀]
    by_cases h0 : d₀ = 0
    · have hd1_eq : d₁ = 1 := by cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ <;> omega
      subst h0 hd1_eq
      cases hx : z[p₁]'hp₁ with
      | beta j => simp [hx, expandSym] at hd₁
      | alpha j => simp [hx, expandSym] at hd₁
      | A =>
        cases hy : z[p₀]'hp₀ with
        | B => simp [hx, hy, expandSym] at hbs_eq
        | beta j => simp [hx, hy, expandSym] at hbs_eq
        | alpha j => simp [expandSym, hs_eq]
        | A =>
          exfalso
          have hsame0 : (bs[s]'(by omega)).1 = (bs[s + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inl hy⟩
          have hsame_q : (bs[s + q]'(by omega)).1 = (bs[s + q + 1]'hs_lt).1 := by
            rw [← hblk0, ← hblk1]; exact hsame0
          have hsame_prev : (bs[s + q - 1]'(by omega)).1 = (bs[s + q - 1 + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inl hx⟩
          exact (expandWord_same_side_props hz).2.1 (s + q - 1) (by omega)
            ⟨hsame_prev, by simpa [show s + q - 1 + 1 = s + q by omega, show s + q - 1 + 2 = s + q + 1 by omega] using hsame_q⟩
      | B =>
        cases hy : z[p₀]'hp₀ with
        | A => simp [hx, hy, expandSym] at hbs_eq
        | alpha j => simp [hx, hy, expandSym] at hbs_eq
        | beta j => simp [expandSym, hs_eq]
        | B =>
          exfalso
          have hsame0 : (bs[s]'(by omega)).1 = (bs[s + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inr hy⟩
          have hsame_q : (bs[s + q]'(by omega)).1 = (bs[s + q + 1]'hs_lt).1 := by
            rw [← hblk0, ← hblk1]; exact hsame0
          have hsame_prev : (bs[s + q - 1]'(by omega)).1 = (bs[s + q - 1 + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inr hx⟩
          exact (expandWord_same_side_props hz).2.1 (s + q - 1) (by omega)
            ⟨hsame_prev, by simpa [show s + q - 1 + 1 = s + q by omega, show s + q - 1 + 2 = s + q + 1 by omega] using hsame_q⟩
    · cases hx : z[p₀]'hp₀ <;> simp [hx, expandSym] at hd₀ ⊢ <;> omega
  · rw [hstep_exp p₁ hp₁]
    by_cases h1 : d₁ = 0
    · have hd0_eq : d₀ = 1 := by cases hx : z[p₀]'hp₀ <;> simp [hx, expandSym] at hd₀ <;> omega
      subst h1 hd0_eq
      cases hx : z[p₀]'hp₀ with
      | beta j => simp [hx, expandSym] at hd₀
      | alpha j => simp [hx, expandSym] at hd₀
      | A =>
        cases hy : z[p₁]'hp₁ with
        | B => simp [hx, hy, expandSym] at hbs_eq
        | beta j => simp [hx, hy, expandSym] at hbs_eq
        | alpha j => simp [expandSym, hsq_eq]
        | A =>
          exfalso
          have hsame_q : (bs[s + q]'(by omega)).1 = (bs[s + q + 1]'hs_lt).1 :=
            (expandWord_same_side_iff hz (t := s + q) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inl hy⟩
          have hsame0 : (bs[s]'(by omega)).1 = (bs[s + 1]'(by omega)).1 := by
            rw [hblk0, hblk1]; exact hsame_q
          have hsame_prev : (bs[s - 1]'(by omega)).1 = (bs[s - 1 + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s - 1) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inl hx⟩
          exact (expandWord_same_side_props hz).2.1 (s - 1) (by omega)
            ⟨hsame_prev, by simpa [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] using hsame0⟩
      | B =>
        cases hy : z[p₁]'hp₁ with
        | A => simp [hx, hy, expandSym] at hbs_eq
        | alpha j => simp [hx, hy, expandSym] at hbs_eq
        | beta j => simp [expandSym, hsq_eq]
        | B =>
          exfalso
          have hsame_q : (bs[s + q]'(by omega)).1 = (bs[s + q + 1]'hs_lt).1 :=
            (expandWord_same_side_iff hz (t := s + q) (by omega)).mpr ⟨p₁, hp₁, by omega, Or.inr hy⟩
          have hsame0 : (bs[s]'(by omega)).1 = (bs[s + 1]'(by omega)).1 := by
            rw [hblk0, hblk1]; exact hsame_q
          have hsame_prev : (bs[s - 1]'(by omega)).1 = (bs[s - 1 + 1]'(by omega)).1 :=
            (expandWord_same_side_iff hz (t := s - 1) (by omega)).mpr ⟨p₀, hp₀, by omega, Or.inr hx⟩
          exact (expandWord_same_side_props hz).2.1 (s - 1) (by omega)
            ⟨hsame_prev, by simpa [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] using hsame0⟩
    · cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ ⊢ <;> omega

/-- Right-cut helper for `F_avoidsExpGt_case2B`: if `bs[sb + q]` and `bs[sb + 2*q]` have opposite
    sides (or `sb + 2*q = bs.length`), then `pre.length + v.length ≤ blockPos r bs (sb + 2 * q) + 2`. -/
lemma F_avoidsExpGt_case2B_cut_right {r T : ℕ} (hr : 2 ≤ r)
    {pre v suf : List ℕ} (heq : pre ++ v ++ suf = F r (2 * r + 1 + T))
    {p sb q : ℕ} (hper : HasPeriod v p)
    (hbdb : sb + 2 * q ≤ (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (hle_a : pre.length ≤ blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + q) + 2)
    (hbp_eq : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + 2 * q) =
              blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + q) + p)
    (hdiff : ∀ (hlt : sb + 2 * q < (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length),
      ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[sb + q]'(by omega)).1 ≠
      ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[sb + 2 * q]'hlt).1) :
    pre.length + v.length ≤
      blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + 2 * q) + 2 := by
  let k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set bs := expandWord k hk1 z
  change sb + 2 * q ≤ bs.length at hbdb
  change pre.length ≤ blockPos r bs (sb + q) + 2 at hle_a
  change blockPos r bs (sb + 2 * q) = blockPos r bs (sb + q) + p at hbp_eq
  change ∀ (hlt : sb + 2 * q < bs.length), (bs[sb + q]'(by omega)).1 ≠ (bs[sb + 2 * q]'hlt).1 at hdiff
  change pre.length + v.length ≤ blockPos r bs (sb + 2 * q) + 2
  have hF_rb : F r (k + T) = renderBlocks r bs ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r T]
  by_cases hend : sb + 2 * q = bs.length
  · have hlen := congrArg List.length heq
    rw [hF_rb] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [← blockPos_last r bs, ← hend] at hlen; omega
  · have hlt : sb + 2 * q < bs.length := by omega
    have hne_side := hdiff hlt
    by_contra hgt_end
    have h1 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := sb + q) (by omega) (d := 0) (blockWord_length_pos hr _)
    have h2 := renderBlocks_getElem?_in_block (r := r) (bs := bs) (t := sb + 2 * q) hlt (d := 0) (blockWord_length_pos hr _)
    simp only [Nat.add_zero] at h1 h2
    have hper_eq : (renderBlocks r bs ++ [0, 0])[blockPos r bs (sb + q) + 2]? =
        (renderBlocks r bs ++ [0, 0])[blockPos r bs (sb + 2 * q) + 2]? := by
      rw [← hF_rb, ← heq]
      have ha1 : (pre ++ v ++ suf)[blockPos r bs (sb + q) + 2]? = v[blockPos r bs (sb + q) + 2 - pre.length]? := by
        rw [List.append_assoc, List.getElem?_append_right hle_a, List.getElem?_append_left (by omega)]
      have ha2 : (pre ++ v ++ suf)[blockPos r bs (sb + 2 * q) + 2]? = v[blockPos r bs (sb + q) + 2 - pre.length + p]? := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
            show blockPos r bs (sb + 2 * q) + 2 - pre.length = blockPos r bs (sb + q) + 2 - pre.length + p by omega,
            List.getElem?_append_left (by omega)]
      rw [ha1, ha2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some (hper.2 (blockPos r bs (sb + q) + 2 - pre.length) (by omega))
    rw [h1, h2, blockWord_getElem_zero hr, blockWord_getElem_zero hr] at hper_eq
    have heq' := Option.some.inj hper_eq
    cases h1' : (bs[sb + q]'(by omega)).1 <;> cases h2' : (bs[sb + 2 * q]'hlt).1 <;>
      simp [h1', h2'] at hne_side heq' <;> omega

/-- Aligned finish helper for `F_avoidsExpGt_case2B`. -/
lemma F_avoidsExpGt_case2B_aligned {r T : ℕ} (hr : 2 ≤ r)
    {pre v suf : List ℕ} (heq : pre ++ v ++ suf = F r (2 * r + 1 + T))
    {p q t₀ t₁ sb : ℕ} (hper : HasPeriod v p) (hq2 : 2 ≤ q)
    (hp_ge_top : Lval r (2 * r + 1 + 2 * r) ≤ p)
    (ht01 : t₀ < t₁) (ht1 : t₁ < (sigmaIter (2 * r + 1) (by omega) T [.A]).length)
    (hsb : sb = (expandWord (2 * r + 1) (by omega) ((sigmaIter (2 * r + 1) (by omega) T [.A]).take t₀)).length)
    (hsqb : sb + q = (expandWord (2 * r + 1) (by omega) ((sigmaIter (2 * r + 1) (by omega) T [.A]).take t₁)).length)
    (hbdb : sb + 2 * q ≤ (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (hblb : ∀ j (hj : j < q),
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[sb + j]'(by omega) =
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[sb + q + j]'(by omega))
    (hpb1 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + q) =
            blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) sb + p)
    (hpb2 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + 2 * q) =
            blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + q) + p)
    (hab : pre.length ≤ blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) sb)
    (hbb : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (sb + q) ≤ pre.length + v.length)
    (hgap_a : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) sb - pre.length ≤ 2 * (R r).length + 3) :
    ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
  let k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set bs := expandWord k hk1 z
  change t₁ < z.length at ht1
  change sb = (expandWord k hk1 (z.take t₀)).length at hsb
  change sb + q = (expandWord k hk1 (z.take t₁)).length at hsqb
  change sb + 2 * q ≤ bs.length at hbdb
  change ∀ j (hj : j < q), bs[sb + j]'(by omega) = bs[sb + q + j]'(by omega) at hblb
  change blockPos r bs (sb + q) = blockPos r bs sb + p at hpb1
  change blockPos r bs (sb + 2 * q) = blockPos r bs (sb + q) + p at hpb2
  change pre.length ≤ blockPos r bs sb at hab
  change blockPos r bs (sb + q) ≤ pre.length + v.length at hbb
  change blockPos r bs sb - pre.length ≤ 2 * (R r).length + 3 at hgap_a
  have hz : ValidZ k hk1 z := validZ_sigmaIter T (validZ_singleton_A k hk1)
  have hbp_exp : ∀ t, blockPos r bs (expandWord k hk1 (z.take t)).length = (piWord r (z.take t)).length := by
    intro t; unfold blockPos
    have hpre : expandWord k hk1 (z.take t) <+: bs := by
      refine ⟨expandWord k hk1 (z.drop t), ?_⟩; rw [← expandWord_append, List.take_append_drop]
    rcases hpre with ⟨rest, hrest⟩
    have htk : bs.take (expandWord k hk1 (z.take t)).length = expandWord k hk1 (z.take t) := by
      conv_lhs => rw [← hrest, List.take_left]
    rw [htk, ← piWord_eq_renderBlocks]
  have hstep_exp : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  have hget_bs : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (expandSym k hk1 (z[t]'ht)).length),
      bs[(expandWord k hk1 (z.take t)).length + d]? = some ((expandSym k hk1 (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (expandSym k hk1) z ht hd
  have hfin_top : v.length ≤ 2 * p + 2 * (R r).length + 5 →
      ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
    intro hv_le
    have har := top_alpha_beta_arith hr
    have h1 : ((R r).length + 1) * (2 * (R r).length + 5) ≤ p := har.trans hp_ge_top
    calc ((R r).length + 1) * v.length
        ≤ ((R r).length + 1) * (2 * p + (2 * (R r).length + 5)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (R r).length + 2) * p + ((R r).length + 1) * (2 * (R r).length + 5) := by ring
      _ ≤ (2 * (R r).length + 2) * p + p := Nat.add_le_add_left h1 _
      _ = (2 * (R r).length + 3) * p := by ring
  rcases expandWord_block_square_lift (hk := hk2) hz ht01 ht1 hq2 hsb hsqb hbdb hblb with
    ⟨ht2_le, htk_m1, hpos_m1, hlast_cases⟩
  have hp_pi : p = (piWord r ((z.drop t₀).take (t₁ - t₀))).length := by
    have h1 : (piWord r (z.take t₁)).length = (piWord r (z.take t₀)).length + p := by
      rw [← hbp_exp t₁, ← hbp_exp t₀, ← hsqb, ← hsb, hpb1]
    have hsp : z.take t₁ = z.take t₀ ++ (z.drop t₀).take (t₁ - t₀) := by
      rw [← List.take_add, show t₀ + (t₁ - t₀) = t₁ by omega]
    rw [hsp, piWord_append, List.length_append] at h1; omega
  rcases hlast_cases with hlast_eq | ⟨hal, hA⟩ | ⟨hbe, hB⟩
  · have hsq_z : (z.drop t₀).take (t₁ - t₀) = (z.drop (t₀ + (t₁ - t₀))).take (t₁ - t₀) := by
      rw [show t₀ + (t₁ - t₀) = t₁ by omega]
      have hlen1 : t₁ - t₀ = (t₁ - t₀ - 1) + 1 := by omega
      conv_lhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
      conv_rhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
      rw [htk_m1]; congr 2
      simp only [List.getElem_drop, show t₀ + (t₁ - t₀ - 1) = t₁ - 1 by omega]
      exact hlast_eq
    exact symbolic_square_overlap_bound hr heq (i₀ := t₀) (q_z := t₁ - t₀) (by omega)
      (by change t₀ + 2 * (t₁ - t₀) ≤ z.length; omega)
      hsq_z hp_pi hper (by rw [← hbp_exp t₀, ← hsb]; exact hab)
      (by rw [show t₀ + (t₁ - t₀) = t₁ by omega, ← hbp_exp t₁, ← hsqb]; exact hbb)
  · have hend_le := F_avoidsExpGt_case2B_cut_right hr heq hper hbdb
      (by change pre.length ≤ blockPos r bs (sb + q) + 2; omega) hpb2 (by
      intro hlt_e
      have hal' : z[t₁ - 1]? = some (.alpha ⟨2 * r, by omega⟩) := by
        rw [List.getElem?_eq_getElem (by omega), hal]; congr 2
      have hfl := (hz.alpha_flank (t₁ - 1) ⟨2 * r, by omega⟩ hal').2.2
      have hzt1 : z[t₁]'ht1 = .B := getElem_of_getElem?_eq_some ht1 (by simpa [show t₁ - 1 + 1 = t₁ by omega] using hfl)
      have h1 := hget_bs t₁ ht1 0 (by rw [hzt1]; simp [expandSym])
      rw [Nat.add_zero, ← hsqb, List.getElem?_eq_getElem (by omega)] at h1
      have hstep_al : sb + q = (expandWord k hk1 (z.take (t₁ - 1))).length + 1 := by
        rw [hsqb, show t₁ = (t₁ - 1) + 1 by omega, hstep_exp (t₁ - 1) (by omega), hal]; simp [expandSym]
      have h2 := hget_bs (t₁ + (t₁ - t₀ - 1)) (by omega) 1 (by rw [hA]; simp [expandSym])
      rw [hpos_m1, show (expandWord k hk1 (z.take (t₁ - 1))).length + q + 1 = sb + 2 * q by omega,
          List.getElem?_eq_getElem hlt_e] at h2
      rw [Option.some.inj h1, Option.some.inj h2]; simp [hzt1, hA, expandSym])
    change pre.length + v.length ≤ blockPos r bs (sb + 2 * q) + 2 at hend_le
    exact hfin_top (by omega)
  · have hend_le := F_avoidsExpGt_case2B_cut_right hr heq hper hbdb
      (by change pre.length ≤ blockPos r bs (sb + q) + 2; omega) hpb2 (by
      intro hlt_e
      have hbe' : z[t₁ - 1]? = some (.beta ⟨2 * r, by omega⟩) := by
        rw [List.getElem?_eq_getElem (by omega), hbe]; congr 2
      have hfl := (hz.beta_flank (t₁ - 1) ⟨2 * r, by omega⟩ hbe').2.2
      have hzt1 : z[t₁]'ht1 = .A := getElem_of_getElem?_eq_some ht1 (by simpa [show t₁ - 1 + 1 = t₁ by omega] using hfl)
      have h1 := hget_bs t₁ ht1 0 (by rw [hzt1]; simp [expandSym])
      rw [Nat.add_zero, ← hsqb, List.getElem?_eq_getElem (by omega)] at h1
      have hstep_be : sb + q = (expandWord k hk1 (z.take (t₁ - 1))).length + 1 := by
        rw [hsqb, show t₁ = (t₁ - 1) + 1 by omega, hstep_exp (t₁ - 1) (by omega), hbe]; simp [expandSym]
      have h2 := hget_bs (t₁ + (t₁ - t₀ - 1)) (by omega) 1 (by rw [hB]; simp [expandSym])
      rw [hpos_m1, show (expandWord k hk1 (z.take (t₁ - 1))).length + q + 1 = sb + 2 * q by omega,
          List.getElem?_eq_getElem hlt_e] at h2
      rw [Option.some.inj h1, Option.some.inj h2]; simp [hzt1, hB, expandSym])
    change pre.length + v.length ≤ blockPos r bs (sb + 2 * q) + 2 at hend_le
    exact hfin_top (by omega)

/-- **Main Case 2B (`m ≥ q`, `q ≥ 2`, `O ≥ 3`):** Given a synchronized overlap from
    `block_sync_overlap` with `q ≤ m`, `2 ≤ q`, prove
    `((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p`. -/
lemma F_avoidsExpGt_case2B {r T : ℕ} (hr : 2 ≤ r)
    {pre v suf : List ℕ} (heq : pre ++ v ++ suf = F r (2 * r + 1 + T))
    {p s q m : ℕ} (hper : HasPeriod v p) (hq2 : 2 ≤ q) (hm_ge : q ≤ m)
    (hsqm_le : s + q + m ≤ (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length)
    (ha_le_s : pre.length ≤ blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) s)
    (hbp_sm_p2 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + m) + p + 2 ≤
                 pre.length + v.length)
    (hpos_m : ∀ j ≤ m,
      blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q + j) =
      blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + j) + p)
    (hblk_m : ∀ j (hj : j < m),
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + j]'(by omega) =
      (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q + j]'(by omega))
    (hlL_le_sq1 : blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) s - pre.length ≤
                  (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega))).length + 1)
    (hlL_side : 1 ≤ blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) s - pre.length →
                ∃ (hs1 : 1 ≤ s), ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s - 1]'(by omega)).1 =
                        ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + q - 1]'(by omega)).1)
    (hlR_end : s + q + m = (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length →
               (pre.length + v.length) - (blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q + m) + 2) = 0)
    (hlR_mid : s + q + m < (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])).length →
               (pre.length + v.length) - (blockPos r (expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A])) (s + q + m) + 2) ≤
                 (blockWord r ((expandWord (2 * r + 1) (by omega) (sigmaIter (2 * r + 1) (by omega) T [.A]))[s + m]'(by omega))).length + 1) :
    ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
  by_cases hle2p : v.length ≤ 2 * p
  · nlinarith [hper.1]
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set bs := expandWord k hk1 z
  have hz_len : (sigmaIter (2 * r + 1) (by omega) T [.A]).length = z.length := rfl
  have hlen_bs : (expandWord k hk1 z).length = bs.length := rfl
  change s + q + m ≤ bs.length at hsqm_le
  change pre.length ≤ blockPos r bs s at ha_le_s
  change blockPos r bs (s + m) + p + 2 ≤ pre.length + v.length at hbp_sm_p2
  change ∀ j ≤ m, blockPos r bs (s + q + j) = blockPos r bs (s + j) + p at hpos_m
  change ∀ j (hj : j < m), bs[s + j]'(by omega) = bs[s + q + j]'(by omega) at hblk_m
  change blockPos r bs s - pre.length ≤ (blockWord r (bs[s + q - 1]'(by omega))).length + 1 at hlL_le_sq1
  change 1 ≤ blockPos r bs s - pre.length → ∃ (hs1 : 1 ≤ s),
    (bs[s - 1]'(by omega)).1 = (bs[s + q - 1]'(by omega)).1 at hlL_side
  change s + q + m = bs.length → (pre.length + v.length) - (blockPos r bs (s + q + m) + 2) = 0 at hlR_end
  change s + q + m < bs.length → (pre.length + v.length) - (blockPos r bs (s + q + m) + 2) ≤
    (blockWord r (bs[s + m]'(by omega))).length + 1 at hlR_mid
  change pre ++ v ++ suf = F r (k + T) at heq
  have hz : ValidZ k hk1 z := validZ_sigmaIter T (validZ_singleton_A k hk1)
  have hF_rb : F r (k + T) = renderBlocks r bs ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r T]
  have hbp_exp : ∀ t, blockPos r bs (expandWord k hk1 (z.take t)).length = (piWord r (z.take t)).length := by
    intro t; unfold blockPos
    have hpre : expandWord k hk1 (z.take t) <+: bs := by
      refine ⟨expandWord k hk1 (z.drop t), ?_⟩; rw [← expandWord_append, List.take_append_drop]
    rcases hpre with ⟨rest, hrest⟩
    have htk : bs.take (expandWord k hk1 (z.take t)).length = expandWord k hk1 (z.take t) := by
      conv_lhs => rw [← hrest, List.take_left]
    rw [htk, ← piWord_eq_renderBlocks]
  have hstep_exp : ∀ (t : ℕ) (ht : t < z.length),
      (expandWord k hk1 (z.take (t + 1))).length =
        (expandWord k hk1 (z.take t)).length + (expandSym k hk1 (z[t]'ht)).length := by
    intro t ht; rw [List.take_succ_eq_append_getElem ht, expandWord_append, List.length_append]; simp [expandWord]
  have hget_bs : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (expandSym k hk1 (z[t]'ht)).length),
      bs[(expandWord k hk1 (z.take t)).length + d]? = some ((expandSym k hk1 (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (expandSym k hk1) z ht hd
  have hbw_le_top : ∀ b : ElemBlock k, (blockWord r b).length ≤ 2 * (R r).length + 1 := by
    intro b; unfold blockWord
    have hle : (Pext r b.2.val).length ≤ (Pext r (2 * r)).length := by
      rcases eq_or_lt_of_le (show b.2.val ≤ 2 * r by have := b.2.isLt; omega) with he | hlt
      · rw [he]
      · exact (Pext_length_strictMono hr hlt (by omega)).le
    rw [Pext_top] at hle; unfold Ptop at hle
    cases b.1 <;> simp at hle ⊢ <;> omega
  have hcut_right : ∀ sb (hbdb : sb + 2 * q ≤ bs.length),
      pre.length ≤ blockPos r bs (sb + q) + 2 →
      blockPos r bs (sb + 2 * q) = blockPos r bs (sb + q) + p →
      (∀ (hlt : sb + 2 * q < bs.length), (bs[sb + q]'(by omega)).1 ≠ (bs[sb + 2 * q]'hlt).1) →
      pre.length + v.length ≤ blockPos r bs (sb + 2 * q) + 2 :=
    fun sb hbdb hle_a hbp_eq hdiff => F_avoidsExpGt_case2B_cut_right hr heq hper hbdb hle_a hbp_eq hdiff
  have hp_sq : blockPos r bs (s + q) = blockPos r bs s + p := by simpa using hpos_m 0 (Nat.zero_le m)
  have hp_s2q : blockPos r bs (s + 2 * q) = blockPos r bs (s + q) + p := by
    have := hpos_m q hm_ge; rw [show s + q + q = s + 2 * q by omega] at this; exact this
  have hbp_sq_le_end : blockPos r bs (s + q) ≤ pre.length + v.length := by
    have hle_m : blockPos r bs (s + q) ≤ blockPos r bs (s + m) := by
      rcases eq_or_lt_of_le hm_ge with rfl | hlt
      · exact le_refl _
      · exact (blockPos_strictMono hr bs (by omega) (by omega)).le
    omega
  have hp_ge_top : Lval r (2 * r + 1 + 2 * r) ≤ p := by
    have := block_square_period_ge hr hq2 (s₀ := s) (by omega) (fun j hj => hblk_m j (by omega))
    change Lval r (2 * r + 1 + 2 * r) ≤ blockPos r bs (s + q) - blockPos r bs s at this
    omega
  have hfin_top : v.length ≤ 2 * p + 2 * (R r).length + 5 →
      ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
    intro hv_le
    have har := top_alpha_beta_arith hr
    have h1 : ((R r).length + 1) * (2 * (R r).length + 5) ≤ p := har.trans hp_ge_top
    calc ((R r).length + 1) * v.length
        ≤ ((R r).length + 1) * (2 * p + (2 * (R r).length + 5)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (R r).length + 2) * p + ((R r).length + 1) * (2 * (R r).length + 5) := by ring
      _ ≤ (2 * (R r).length + 2) * p + p := Nat.add_le_add_left h1 _
      _ = (2 * (R r).length + 3) * p := by ring
  have hfinish_aligned : ∀ (t₀ t₁ sb : ℕ), t₀ < t₁ → t₁ < z.length →
      sb = (expandWord k hk1 (z.take t₀)).length →
      sb + q = (expandWord k hk1 (z.take t₁)).length →
      (hbdb : sb + 2 * q ≤ bs.length) →
      (∀ j (hj : j < q), bs[sb + j]'(by omega) = bs[sb + q + j]'(by omega)) →
      blockPos r bs (sb + q) = blockPos r bs sb + p →
      blockPos r bs (sb + 2 * q) = blockPos r bs (sb + q) + p →
      pre.length ≤ blockPos r bs sb →
      blockPos r bs (sb + q) ≤ pre.length + v.length →
      blockPos r bs sb - pre.length ≤ 2 * (R r).length + 3 →
      ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p :=
    fun t₀ t₁ sb ht01 ht1 hsb hsqb hbdb hblb hpb1 hpb2 hab hbb hgap_a =>
      F_avoidsExpGt_case2B_aligned hr heq hper hq2 hp_ge_top ht01 ht1 hsb hsqb hbdb hblb hpb1 hpb2 hab hbb hgap_a
  -- Locate `s` and `s + q` in `z`:
  rcases expandWord_locate z (show s < bs.length by omega) with ⟨p₀, hp₀, d₀, hd₀, hs_eq, hgs⟩
  rcases expandWord_locate z (show s + q < bs.length by omega) with ⟨p₁, hp₁, d₁, hd₁, hsq_eq, hgsq⟩
  have hp01 : p₀ < p₁ := by
    by_contra hge
    by_cases heq' : p₀ = p₁
    · subst heq'
      have hlen2 : (expandSym k hk1 (z[p₀]'hp₀)).length ≤ 2 := by cases z[p₀]'hp₀ <;> simp [expandSym]
      omega
    · have hmono : ∀ a b, a < b → b ≤ z.length →
          (expandWord k hk1 (z.take a)).length < (expandWord k hk1 (z.take b)).length := by
        intro a b hab hb
        induction b with
        | zero => omega
        | succ t ih =>
          have hs := hstep_exp t (by omega); have hp : 0 < (expandSym k hk1 (z[t]'(by omega))).length := by cases z[t]'(by omega) <;> simp [expandSym]
          by_cases hat : a = t
          · subst hat; omega
          · exact (ih (by omega) (by omega)).trans (by omega)
      have hle1 : (expandWord k hk1 (z.take (p₁ + 1))).length ≤ (expandWord k hk1 (z.take p₀)).length := by
        rcases eq_or_lt_of_le (show p₁ + 1 ≤ p₀ by omega) with he | hlt
        · rw [he]
        · exact (hmono (p₁ + 1) p₀ hlt (by omega)).le
      have hs := hstep_exp p₁ hp₁; omega
  have hblk0 : bs[s]'(by omega) = bs[s + q]'(by omega) := by simpa using hblk_m 0 (by omega)
  have hbs_eq : (expandSym k hk1 (z[p₀]'hp₀))[d₀]'hd₀ = (expandSym k hk1 (z[p₁]'hp₁))[d₁]'hd₁ := by
    rw [List.getElem?_eq_getElem (by omega)] at hgs hgsq
    rw [← Option.some.inj hgs, ← Option.some.inj hgsq, hblk0]
  by_cases hd01 : d₀ = 0 ∧ d₁ = 0
  · exact hfinish_aligned p₀ p₁ s hp01 hp₁ (by omega) (by omega) (by omega) (fun j hj => hblk_m j (by omega))
      hp_sq hp_s2q ha_le_s hbp_sq_le_end (by have := hbw_le_top (bs[s + q - 1]'(by omega)); omega)
  · -- At least one of `d₀, d₁` is `1`, so `s + 1 = expPos (p₀ + 1)` and `s + q + 1 = expPos (p₁ + 1)`!
    rcases F_avoidsExpGt_case2B_steps (hk := hk2) hz hq2 (by omega) hp₀ hp₁ hd₀ hd₁ hs_eq hsq_eq
      hblk0 (hblk_m 1 (by omega)) hbs_eq hd01 with ⟨hstep0, hstep1⟩
    -- Shared helper: when `¬ (d₀ = 1 ∧ d₁ = 1)`, we ALWAYS have `l_L = 0` (`pre.length = blockPos s`)!
    have hlL0_of_ne : ¬ (d₀ = 1 ∧ d₁ = 1) → blockPos r bs s - pre.length = 0 := fun hnotboth =>
      F_avoidsExpGt_case2B_hlL0 (hk := hk2) hz hq2 (by omega) hp₀ hp₁ hd₀ hd₁ hs_eq hsq_eq hblk0 hd01 hnotboth hlL_side
    -- Subcase A: `s + 2 * q < bs.length ∧ bs[s + q] = bs[s + 2 * q]` (shift to `s + 1`!)
    -- Subcase B: `s + 2 * q = bs.length ∨ bs[s + q] ≠ bs[s + 2 * q]` (`m = q`, bound `O ≤ 2 * |R| + 4`!).
    by_cases hext : ∃ (hlt : s + 2 * q < bs.length), bs[s + q]'(by omega) = bs[s + 2 * q]'hlt
    · rcases hext with ⟨hext_lt, hext_eq⟩
      have hp1_1 : p₁ + 1 < z.length := by
        by_contra hge
        have hlast : (expandWord k hk1 (z.take (p₁ + 1))).length = bs.length := by
          rw [List.take_of_length_le (by omega)]
        omega
      have hbl1 : ∀ j (hj : j < q), bs[s + 1 + j]'(by omega) = bs[s + 1 + q + j]'(by omega) := by
        intro j hj
        by_cases hj_last : j + 1 < q
        · simpa [show s + 1 + j = s + (j + 1) by omega, show s + 1 + q + j = s + q + (j + 1) by omega] using
            hblk_m (j + 1) (by omega)
        · have hj_eq : j = q - 1 := by omega
          subst hj_eq
          simpa [show s + 1 + (q - 1) = s + q by omega, show s + 1 + q + (q - 1) = s + 2 * q by omega] using hext_eq
      have hp1_bp : blockPos r bs (s + 1 + q) = blockPos r bs (s + 1) + p := by
        simpa [show s + 1 + q = s + q + 1 by omega] using hpos_m 1 (by omega)
      have hp2_bp : blockPos r bs (s + 1 + 2 * q) = blockPos r bs (s + 1 + q) + p := by
        have h3 := blockPos_succ r (bs := bs) (t := s + q) (by omega)
        have h4 := blockPos_succ r (bs := bs) (t := s + 2 * q) hext_lt
        rw [show s + 1 + 2 * q = s + 2 * q + 1 by omega, show s + 1 + q = s + q + 1 by omega,
            h4, h3, ← hext_eq]
        omega
      have hbp_sq1_le : blockPos r bs (s + 1 + q) ≤ pre.length + v.length := by
        have hle_2q : blockPos r bs (s + 1 + q) ≤ blockPos r bs (s + 2 * q) := by
          rcases eq_or_lt_of_le (show s + 1 + q ≤ s + 2 * q by omega) with he | hlt
          · rw [he]
          · exact (blockPos_strictMono hr bs hlt (by omega)).le
        have hle_m : blockPos r bs (s + 2 * q) ≤ blockPos r bs (s + q + m) := by
          rcases eq_or_lt_of_le (show s + 2 * q ≤ s + q + m by omega) with he | hlt
          · rw [he]
          · exact (blockPos_strictMono hr bs hlt hsqm_le).le
        have := hpos_m m (le_refl m)
        omega
      have ha_le_s1 : pre.length ≤ blockPos r bs (s + 1) := by
        have := blockPos_strictMono hr bs (t₁ := s) (t₂ := s + 1) (by omega) (by omega); omega
      by_cases hboth1 : d₀ = 1 ∧ d₁ = 1
      · rcases expandWord_block_square_lift (hk := hk2) hz (show p₀ + 1 < p₁ + 1 by omega) hp1_1 hq2
          hstep0 (by rw [show s + 1 + q = s + q + 1 by omega]; exact hstep1) (by omega) hbl1 with
          ⟨ht2_le, htk_m1, _, hlast_cases⟩
        have hlast_eq : z[p₁ + 1 - 1]'(by omega) = z[p₁ + 1 + (p₁ + 1 - (p₀ + 1) - 1)]'(by omega) := by
          rcases hlast_cases with h | ⟨hal, _⟩ | ⟨hbe, _⟩
          · exact h
          · exfalso
            have hal' : z[p₁]'hp₁ = .alpha ⟨k - 1, by omega⟩ := by simpa [Nat.add_sub_cancel] using hal
            cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ hboth1 hal' <;> omega
          · exfalso
            have hbe' : z[p₁]'hp₁ = .beta ⟨k - 1, by omega⟩ := by simpa [Nat.add_sub_cancel] using hbe
            cases hx : z[p₁]'hp₁ <;> simp [hx, expandSym] at hd₁ hboth1 hbe' <;> omega
        have hsq_z : (z.drop (p₀ + 1)).take (p₁ - p₀) = (z.drop (p₀ + 1 + (p₁ - p₀))).take (p₁ - p₀) := by
          rw [show p₀ + 1 + (p₁ - p₀) = p₁ + 1 by omega]
          have hlen1 : p₁ - p₀ = (p₁ - p₀ - 1) + 1 := by omega
          conv_lhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
          conv_rhs => rw [hlen1, List.take_succ_eq_append_getElem (by simp; omega)]
          simp only [show p₁ + 1 - (p₀ + 1) - 1 = p₁ - p₀ - 1 by omega] at htk_m1 hlast_eq
          rw [htk_m1]; congr 2
          simp only [List.getElem_drop, show p₀ + 1 + (p₁ - p₀ - 1) = p₁ by omega]
          simpa [Nat.add_sub_cancel] using hlast_eq
        have hp_pi : p = (piWord r ((z.drop (p₀ + 1)).take (p₁ - p₀))).length := by
          have h1 : (piWord r (z.take (p₁ + 1))).length = (piWord r (z.take (p₀ + 1))).length + p := by
            rw [← hbp_exp (p₁ + 1), ← hbp_exp (p₀ + 1), ← hstep1, ← hstep0]
            simpa [show s + 1 + q = s + q + 1 by omega] using hp1_bp
          have hsp : z.take (p₁ + 1) = z.take (p₀ + 1) ++ (z.drop (p₀ + 1)).take (p₁ - p₀) := by
            rw [← List.take_add, show p₀ + 1 + (p₁ - p₀) = p₁ + 1 by omega]
          rw [hsp, piWord_append, List.length_append] at h1; omega
        exact symbolic_square_overlap_bound hr heq (i₀ := p₀ + 1) (q_z := p₁ - p₀) (by omega) (by omega)
          hsq_z hp_pi hper (by rw [← hbp_exp (p₀ + 1), ← hstep0]; exact ha_le_s1)
          (by rw [show p₀ + 1 + (p₁ - p₀) = p₁ + 1 by omega, ← hbp_exp (p₁ + 1), ← hstep1]; simpa [show s + 1 + q = s + q + 1 by omega] using hbp_sq1_le)
      · have hlL0 := hlL0_of_ne hboth1
        have hgap1 : blockPos r bs (s + 1) - pre.length ≤ 2 * (R r).length + 3 := by
          have hs1 := blockPos_succ r (bs := bs) (t := s) (by omega)
          have htop := hbw_le_top (bs[s]'(by omega))
          have hpre_eq : pre.length = blockPos r bs s :=
            le_antisymm ha_le_s (Nat.sub_eq_zero_iff_le.mp hlL0)
          rw [hpre_eq, hs1, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm 2]
          exact Nat.add_le_add_right htop 2
        exact hfinish_aligned (p₀ + 1) (p₁ + 1) (s + 1) (by omega) hp1_1 hstep0
          (by rw [show s + 1 + q = s + q + 1 by omega]; exact hstep1) (by omega) hbl1
          hp1_bp hp2_bp ha_le_s1 hbp_sq1_le hgap1
    · -- `s + 2 * q = bs.length ∨ bs[s + q] ≠ bs[s + 2 * q]`, hence `m = q`!
      have hm_eq : m = q := by
        by_contra hne_m
        exact hext ⟨by omega, by simpa [show s + q + q = s + 2 * q by omega] using hblk_m q (by omega)⟩
      subst m
      have hv_le : v.length ≤ 2 * p + 2 * (R r).length + 5 := by
        by_cases hboth1 : d₀ = 1 ∧ d₁ = 1
        · -- `bs[s + 2*q - 1] = bs[s + q - 1] = bs[s + q]`, so `s + 2*q = bs.length ∨ bs[s + q].1 ≠ bs[s + 2*q].1`!
          have hend_le := hcut_right s (by omega) (by omega) hp_s2q (by
            intro hlt_e hside_e
            apply hext
            refine ⟨hlt_e, ?_⟩
            have hAB1 : z[p₁]'hp₁ = .A ∨ z[p₁]'hp₁ = .B := by
              cases hx : z[p₁]'hp₁ with
              | A => exact Or.inl rfl
              | B => exact Or.inr rfl
              | beta _ => simp [hx, expandSym] at hd₁; omega
              | alpha _ => simp [hx, expandSym] at hd₁; omega
            have hsame_sq : (bs[s + q - 1]'(by omega)).1 = (bs[s + q]'(by omega)).1 := by
              simpa [show s + q - 1 + 1 = s + q by omega] using
                (expandWord_same_side_iff hz (t := s + q - 1) (by omega)).mpr ⟨p₁, hp₁, by omega, hAB1⟩
            have hsq_eq_prev : bs[s + q - 1]'(by omega) = bs[s + q]'(by omega) := by
              simpa [show s + q - 1 + 1 = s + q by omega] using
                ((expandWord_same_side_props hz).1 (s + q - 1) (by omega)
                  (by simpa [show s + q - 1 + 1 = s + q by omega] using hsame_sq)).1
            have h2q_prev : bs[s + 2 * q - 1]'(by omega) = bs[s + q - 1]'(by omega) := by
              have := (hblk_m (q - 1) (by omega)).symm
              simpa [show s + (q - 1) = s + q - 1 by omega, show s + q + (q - 1) = s + 2 * q - 1 by omega] using this
            have hsame_2q : (bs[s + 2 * q - 1]'(by omega)).1 = (bs[s + 2 * q]'hlt_e).1 := by
              rw [h2q_prev, hsq_eq_prev, hside_e]
            have h2q_eq := ((expandWord_same_side_props hz).1 (s + 2 * q - 1) (by omega)
              (by simpa [show s + 2 * q - 1 + 1 = s + 2 * q by omega] using hsame_2q)).1
            rw [← hsq_eq_prev, ← h2q_prev]
            simpa [show s + 2 * q - 1 + 1 = s + 2 * q by omega] using h2q_eq)
          have htop := hbw_le_top (bs[s + q - 1]'(by omega))
          omega
        · have hlL0 := hlL0_of_ne hboth1
          have hpre_eq : pre.length = blockPos r bs s :=
            le_antisymm ha_le_s (Nat.sub_eq_zero_iff_le.mp hlL0)
          have hlR_le : (pre.length + v.length) - (blockPos r bs (s + 2 * q) + 2) ≤ 2 * (R r).length + 2 := by
            by_cases hend : s + q + q = bs.length
            · have := hlR_end hend
              rw [show s + q + q = s + 2 * q by omega] at this; omega
            · have := hlR_mid (by omega)
              rw [show s + q + q = s + 2 * q by omega] at this
              have htop := hbw_le_top (bs[s + q]'(by omega)); omega
          omega
      exact hfin_top hv_le

/-- **Main Finite-Word Critical Exponent Bound (`F_avoidsExpGt`):**
    For every `r ≥ 2`, `T : ℕ`, every periodic factor `v` of `F r (2 * r + 1 + T)` with period `p`
    satisfies `((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p`. -/
theorem F_avoidsExpGt {r : ℕ} (hr : 2 ≤ r) (T : ℕ) {v : List ℕ}
    (hv_inf : v <:+: F r (2 * r + 1 + T)) {p : ℕ} (hper : HasPeriod v p) :
    ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
  by_cases hle2p : v.length ≤ 2 * p
  · nlinarith [hper.1]
  have hgt : 2 * p + 1 ≤ v.length := by omega
  set k := 2 * r + 1
  have hk1 : 1 ≤ k := by omega
  set z := sigmaIter k hk1 T [.A]
  set bs := expandWord k hk1 z
  have hlen_bs : (expandWord k hk1 z).length = bs.length := rfl
  have hz : ValidZ k hk1 z := validZ_sigmaIter T (validZ_singleton_A k hk1)
  have hF_rb : F r (k + T) = renderBlocks r bs ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r T]
  rw [hF_rb] at hv_inf
  -- Case 1: `[0, 0]` does not occur in `v`.
  by_cases hzz : [0, 0] <:+: v
  swap
  · exact F_avoidsExpGt_no00 hr hv_inf hzz hper
  -- Case 2: `[0, 0]` occurs in `v`; synchronize with `bs` via `block_sync_overlap`.
  rcases hv_inf with ⟨pre, suf, heq_rb⟩
  have heq_F : pre ++ v ++ suf = F r (k + T) := by rw [hF_rb]; exact heq_rb
  rcases block_sync_overlap hr heq_rb hper hgt hzz with
    ⟨s, q, m, hq1, hsqm_le, hm_ge, ha_le_s, hbp_sm_p2, hpos_m, hblk_m,
     hident, hlL_le_sq1, hlL_s0, hlL_s1, hlL_side, hlR_end, hlR_mid⟩
  set O := v.length - 2 * p
  have hO1 : 1 ≤ O := by omega
  have hv_eq : v.length = 2 * p + O := by omega
  have hgoal_of_O : ((R r).length + 1) * O ≤ p →
      ((R r).length + 1) * v.length ≤ (2 * (R r).length + 3) * p := by
    intro hO; rw [hv_eq]
    calc ((R r).length + 1) * (2 * p + O)
        = (2 * (R r).length + 2) * p + ((R r).length + 1) * O := by ring
      _ ≤ (2 * (R r).length + 2) * p + p := Nat.add_le_add_left hO _
      _ = (2 * (R r).length + 3) * p := by ring
  set l_L := blockPos r bs s - pre.length
  set l_R := (pre.length + v.length) - (blockPos r bs (s + q + m) + 2)
  have hp_sq : blockPos r bs (s + q) = blockPos r bs s + p := by simpa using hpos_m 0 (Nat.zero_le m)
  have hprops := expandWord_same_side_props hz
  have hbw_top : ∀ b : ElemBlock k, b.2.val = 2 * r → (blockWord r b).length = 2 * (R r).length + 1 := by
    intro b hb2; unfold blockWord; rw [hb2, Pext_top]; unfold Ptop; cases b.1 <;> simp <;> omega
  have hbw_le_top : ∀ b : ElemBlock k, (blockWord r b).length ≤ 2 * (R r).length + 1 := by
    intro b; unfold blockWord
    have hle : (Pext r b.2.val).length ≤ (Pext r (2 * r)).length := by
      rcases eq_or_lt_of_le (show b.2.val ≤ 2 * r by have := b.2.isLt; omega) with he | hlt
      · rw [he]
      · exact (Pext_length_strictMono hr hlt (by omega)).le
    rw [Pext_top] at hle; unfold Ptop at hle; cases b.1 <;> simp at hle ⊢ <;> omega
  -- Subcase `q = 1`:
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have hp_len : p = 2 + (blockWord r (bs[s]'(by omega))).length := by
      have := blockPos_succ r (bs := bs) (t := s) (by omega); omega
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.add_zero, Nat.sub_self] at hident
      have hlL_le : l_L ≤ (blockWord r (bs[s]'(by omega))).length + 1 := by
        simpa [Nat.add_sub_cancel] using hlL_le_sq1
      have hlR_le : l_R ≤ (blockWord r (bs[s]'(by omega))).length + 1 := by
        by_cases hend : s + 1 = bs.length
        · have := hlR_end hend; omega
        · exact (hlR_mid (by omega)).1
      -- Cannot have BOTH `1 ≤ l_L` and `1 ≤ l_R` (else 3 consecutive same-side blocks)!
      have hnot_both : ¬ (1 ≤ l_L ∧ 1 ≤ l_R) := by
        rintro ⟨h1, h2⟩
        rcases hlL_side h1 with ⟨hs1, hsideL⟩
        have hlt_end : s + 1 < bs.length := by
          by_contra hge; exact absurd (hlR_end (by omega)) (by omega)
        have hsideR := (hlR_mid hlt_end).2.2 h2
        simp only [Nat.add_sub_cancel, Nat.add_zero] at hsideL hsideR
        exact hprops.2.1 (s - 1) (by omega)
          ⟨by simpa [show s - 1 + 1 = s by omega] using hsideL,
           by simpa [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] using hsideR⟩
      have hbs_top : (bs[s]'(by omega)).2.val = 2 * r := by
        by_cases h1 : 1 ≤ l_L
        · rcases hlL_side h1 with ⟨hs1, hsideL⟩
          simp only [Nat.add_sub_cancel] at hsideL
          have hp2 := hprops.1 (s - 1) (by omega) (by simpa [show s - 1 + 1 = s by omega] using hsideL)
          have heq' : bs[s - 1]'(by omega) = bs[s]'(by omega) := by
            simpa [show s - 1 + 1 = s by omega] using hp2.1
          rw [← heq']; exact hp2.2
        · have h2 : 1 ≤ l_R := by omega
          have hlt_end : s + 1 < bs.length := by
            by_contra hge; exact absurd (hlR_end (by omega)) (by omega)
          have hsideR := (hlR_mid hlt_end).2.2 h2
          simp only [Nat.add_zero] at hsideR
          exact (hprops.1 s hlt_end hsideR).2
      have hO_eq1 : O = 1 := by omega
      have hp_val : p = 2 * (R r).length + 3 := by rw [hp_len, hbw_top _ hbs_top]; omega
      exact hgoal_of_O (by rw [hO_eq1, hp_val]; omega)
    · -- `1 ≤ m` with `q = 1`: `bs[s] = bs[s + 1]` ⇒ `m = 1, l_L = 0, l_R = 0, O = 2, p = 2 * |R| + 3`!
      have hbs01 : bs[s]'(by omega) = bs[s + 1]'(by omega) := by simpa using hblk_m 0 (by omega)
      have hside01 : (bs[s]'(by omega)).1 = (bs[s + 1]'(by omega)).1 := congrArg Prod.fst hbs01
      have hbs_top : (bs[s]'(by omega)).2.val = 2 * r := (hprops.1 s (by omega) hside01).2
      have hlL0 : l_L = 0 := by
        by_contra hpos
        rcases hlL_side (by omega) with ⟨hs1, hsideL⟩
        simp only [Nat.add_sub_cancel] at hsideL
        exact hprops.2.1 (s - 1) (by omega)
          ⟨by simpa [show s - 1 + 1 = s by omega] using hsideL,
           by simpa [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] using hside01⟩
      have hm_eq1 : m = 1 := by
        by_contra hne1
        have hbs12 : bs[s + 1]'(by omega) = bs[s + 2]'(by omega) := by
          simpa [show s + 1 + 1 = s + 2 by omega] using hblk_m 1 (by omega)
        exact hprops.2.1 s (by omega) ⟨hside01, congrArg Prod.fst hbs12⟩
      subst hm_eq1
      have hlR0 : l_R = 0 := by
        by_contra hpos
        have hlt_end : s + 1 + 1 < bs.length := by
          by_contra hge; exact absurd (hlR_end (by omega)) (by omega)
        have hside12 := (hlR_mid hlt_end).2.2 (by omega)
        exact hprops.2.1 s hlt_end ⟨hside01, by simpa [show s + 1 + 1 = s + 2 by omega] using hside12⟩
      have hO_eq2 : O = 2 := by omega
      have hp_val : p = 2 * (R r).length + 3 := by rw [hp_len, hbw_top _ hbs_top]; omega
      exact hgoal_of_O (by rw [hO_eq2, hp_val]; omega)
  -- Now `2 ≤ q`!
  have hq2 : 2 ≤ q := by omega
  -- Subcase `O ≤ 2`:
  by_cases hO_small : O ≤ 2
  · have hp_ge : 2 * (R r).length + 6 ≤ p := by
      have hs0 := blockPos_succ r (bs := bs) (t := s) (by omega)
      have hs1 := blockPos_succ r (bs := bs) (t := s + 1) (by omega)
      rw [show s + 1 + 1 = s + 2 by omega] at hs1
      have hle_q : blockPos r bs (s + 2) ≤ blockPos r bs (s + q) := by
        rcases eq_or_lt_of_le (show s + 2 ≤ s + q by omega) with he | hlt
        · rw [he]
        · exact (blockPos_strictMono hr bs hlt (by omega)).le
      have hpos0 := blockWord_length_pos hr (bs[s]'(by omega))
      have hpos1 := blockWord_length_pos hr (bs[s + 1]'(by omega))
      rcases hprops.2.2 s (by omega) with htop0 | htop1
      · have h0 : (blockWord r (bs[s]'(by omega))).length = 2 * (R r).length + 1 := hbw_top _ htop0
        omega
      · have h1 : (blockWord r (bs[s + 1]'(by omega))).length = 2 * (R r).length + 1 := hbw_top _ htop1
        omega
    exact hgoal_of_O (by
      calc ((R r).length + 1) * O ≤ ((R r).length + 1) * 2 := Nat.mul_le_mul_left _ hO_small
        _ ≤ p := by omega)
  -- Now `2 ≤ q` AND `3 ≤ O`!
  have hO3 : 3 ≤ O := by omega
  -- Case 2B: `q ≤ m`:
  by_cases hm_q : q ≤ m
  · exact F_avoidsExpGt_case2B hr heq_F hper hq2 hm_q hsqm_le ha_le_s hbp_sm_p2 hpos_m hblk_m
      hlL_le_sq1 hlL_side hlR_end (fun h => (hlR_mid h).1)
  -- Case 2A: `m = q - 1`:
  have hm_eq : m = q - 1 := by omega
  subst hm_eq
  have hsucc_sq1 := blockPos_succ r (bs := bs) (t := s + q - 1) (by omega)
  rw [show s + q - 1 + 1 = s + q by omega] at hsucc_sq1
  have hO_eq_sum : O + (blockWord r (bs[s + q - 1]'(by omega))).length = l_L + l_R := by
    have : s + (q - 1) = s + q - 1 := by omega
    rw [this] at hident
    have hbp_le : blockPos r bs s ≤ blockPos r bs (s + q - 1) :=
      (blockPos_strictMono hr bs (by omega) (by omega)).le
    omega
  have hlR_lt_end : s + q + (q - 1) < bs.length := by
    by_contra hge
    have := hlR_end (by omega); omega
  rcases hlR_mid hlR_lt_end with ⟨hlR_le2, hlR_le3, hlR_side⟩
  have hlR_le2' : l_R ≤ (blockWord r (bs[s + q - 1]'(by omega))).length + 1 := by
    simpa [show s + (q - 1) = s + q - 1 by omega] using hlR_le2
  have hlL_pos : 1 ≤ l_L := by omega
  have hlR_pos : 1 ≤ l_R := by omega
  rcases hlL_side hlL_pos with ⟨hs1, hside12⟩
  have hside23 : (bs[s + q - 1]'(by omega)).1 = (bs[s + 2 * q - 1]'(by omega)).1 := by
    simpa [show s + (q - 1) = s + q - 1 by omega, show s + q + (q - 1) = s + 2 * q - 1 by omega] using
      hlR_side hlR_pos
  have hlL_le1 := hlL_s1 hs1
  have hO_le_top : O ≤ 2 * (R r).length + 3 := by
    have htop := hbw_le_top (bs[s + q - 1]'(by omega)); omega
  -- If `b₁ = b₂` or `b₂ = b₃`, full block square ⇒ `block_square_period_ge` + `top_alpha_beta_arith`!
  by_cases heq12 : bs[s - 1]'(by omega) = bs[s + q - 1]'(by omega)
  · have hbl_prev : ∀ j (hj : j < q), bs[s - 1 + j]'(by omega) = bs[s - 1 + q + j]'(by omega) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simpa [show s - 1 + q = s + q - 1 by omega] using heq12
      · simpa [show s - 1 + j = s + (j - 1) by omega, show s - 1 + q + j = s + q + (j - 1) by omega] using
          hblk_m (j - 1) (by omega)
    have hp_prev : blockPos r bs (s - 1 + q) - blockPos r bs (s - 1) = p := by
      have h1 := blockPos_succ r (bs := bs) (t := s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, heq12] at h1
      rw [show s - 1 + q = s + q - 1 by omega]
      have hbp_le : blockPos r bs (s - 1) ≤ blockPos r bs (s + q - 1) :=
        (blockPos_strictMono hr bs (by omega) (by omega)).le
      omega
    have hp_ge := block_square_period_ge hr hq2 (s₀ := s - 1) (by change s - 1 + 2 * q ≤ bs.length; omega) hbl_prev
    change Lval r (2 * r + 1 + 2 * r) ≤ blockPos r bs (s - 1 + q) - blockPos r bs (s - 1) at hp_ge
    rw [hp_prev] at hp_ge
    have har := top_alpha_beta_arith hr
    exact hgoal_of_O (by
      calc ((R r).length + 1) * O ≤ ((R r).length + 1) * (2 * (R r).length + 5) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ Lval r (2 * r + 1 + 2 * r) := har
        _ ≤ p := hp_ge)
  · by_cases heq23 : bs[s + q - 1]'(by omega) = bs[s + 2 * q - 1]'(by omega)
    · have hbl_cur : ∀ j (hj : j < q), bs[s + j]'(by omega) = bs[s + q + j]'(by omega) := by
        intro j hj
        by_cases hj_last : j < q - 1
        · exact hblk_m j hj_last
        · have hj_eq : j = q - 1 := by omega
          subst hj_eq
          simpa [show s + (q - 1) = s + q - 1 by omega, show s + q + (q - 1) = s + 2 * q - 1 by omega] using heq23
      have hp_ge := block_square_period_ge hr hq2 (s₀ := s) (by change s + 2 * q ≤ bs.length; omega) hbl_cur
      change Lval r (2 * r + 1 + 2 * r) ≤ blockPos r bs (s + q) - blockPos r bs s at hp_ge
      have har := top_alpha_beta_arith hr
      exact hgoal_of_O (by
        calc ((R r).length + 1) * O ≤ ((R r).length + 1) * (2 * (R r).length + 5) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ Lval r (2 * r + 1 + 2 * r) := har
          _ ≤ p := by omega)
    · -- Non-square Case 2A: call `F_avoidsExpGt_case2A_nonsq`!
      have hp_eq2 : blockPos r bs (s + 2 * q - 1) = blockPos r bs (s + q - 1) + p := by
        have := hpos_m (q - 1) (le_refl _)
        simpa [show s + q + (q - 1) = s + 2 * q - 1 by omega, show s + (q - 1) = s + q - 1 by omega] using this
      have hO_bound := F_avoidsExpGt_case2A_nonsq hr (T := T) hs1 hq2 (by change s + 2 * q - 1 < bs.length; omega)
        (Or.inr (by
          change blockPos r bs (s + q - 1) - blockPos r bs (s - 1) ≤ p + 2 * (R r).length + 3
          have h1 := blockPos_succ r (bs := bs) (t := s - 1) (by omega)
          rw [show s - 1 + 1 = s by omega] at h1
          have htop := hbw_le_top (bs[s - 1]'(by omega))
          omega))
        hp_sq hp_eq2 hside12 hside23 heq12 heq23 hlL_le1 hlL_le_sq1
        hlR_le2'
        (by simpa [show s + q + (q - 1) = s + 2 * q - 1 by omega] using hlR_le3)
        hO_eq_sum
      exact hgoal_of_O hO_bound

/-- **Critical Exponent Bound for the Infinite Word `w_odd r`:**
    For every `r ≥ 2`, `w_odd r` avoids every fractional exponent strictly greater than
    `(2 * (R r).length + 3) / ((R r).length + 1) = 2 + 6 / (7 * 4^r - 10)`. -/
theorem w_odd_avoidsExpGt {r : ℕ} (hr : 2 ≤ r) :
    AvoidsExpGt (w_odd r) (2 * (R r).length + 3) ((R r).length + 1) := by
  intro i m t hper
  have h := F_avoidsExpGt hr (i + m) (factor_w_odd_infix_F hr i m) hper
  simpa [factor_length] using h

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
