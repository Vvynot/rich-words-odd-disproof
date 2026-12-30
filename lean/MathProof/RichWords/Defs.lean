module

public import MathProof.RichWords.Spec
import Mathlib.Tactic

@[expose] public section

/-!
# Combinatorics on Words & Richness Foundations

Properties of `IsPal`, `factorsList`, `palFactors`, `IsRich`, `HasUniPalSuffix`,
`factor`, `IsInfRich`, `HasPeriod`, `OverlapFree`, `AvoidsExpGt`, and the
Droubay–Justin–Pirillo palindromic-closure characterization of rich words.
-/

namespace RichWordsOddDisproof

/-! ## Section 1: Combinatorics on Words & Richness Foundations -/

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

lemma factor_length {α : Type*} (w : ℕ → α) (i m : ℕ) :
    (factor w i m).length = m := by
  simp [factor]

/-- A finite word is `2^+`-free (overlap-free) iff no factor has `u.length > 2 * t`. -/
def OverlapFree {α : Type*} (w : List α) : Prop :=
  ∀ u, u <:+: w → ∀ t, HasPeriod u t → u.length ≤ 2 * t

end RichWordsOddDisproof
