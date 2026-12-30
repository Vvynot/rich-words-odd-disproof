module

public import MathProof.RichWords.SquareDescent
import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 4: Wing-Mismatch Overlap Bound and Critical Exponent Upper Bound

Proves `F_avoidsExpGt` and `w_odd_avoidsExpGt`: for every `r ≥ 2`, `w_odd r`
avoids every fractional exponent strictly greater than `(2 * |R r| + 3) / (|R r| + 1)`.
-/

namespace RichWordsOddDisproof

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

end RichWordsOddDisproof
