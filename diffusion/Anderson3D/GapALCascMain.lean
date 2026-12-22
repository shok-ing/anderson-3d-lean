import Anderson3D.GapALCascMix

/-!
# Part A, channel `L`: the full cascade output, generic form

`cascade_mix`: linear part, quadratic part and Schur bridge of one cascade together,
as a statement about finite matrices.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D AndersonTools

noncomputable section

/-- Constant of `cascade_mix`. -/
def cascK (Pm Cr C8 CT Cc Cf R Ks nB : ℝ) : ℝ :=
  8 * (24 * nB ^ 3 * Pm ^ 2 * Cr ^ 2 * Cc ^ 2 * (C8 ^ 2 * Pm ^ 2 + R ^ 2 + CT ^ 2 * Pm ^ 2) +
    24 * Pm ^ 4 * nB ^ 7 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) + 6 * Ks ^ 2 * (Cf + 1) * Cr ^ 4)

variable {Port : Type*} [Fintype Port]

lemma localEnergyB_nonneg {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) (N : Finset Port)
    (f : Port → ℂ) : 0 ≤ TrialUpdates.localEnergyB F N f :=
  add_nonneg (Finset.sum_nonneg fun z _ => edge_nonneg hF f z)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable [DecidableEq Port]

set_option maxHeartbeats 1600000 in
/-- **One cascade in the mixed norm.** Reversal coefficients are `≤ Cc² λ²/t` at marked pairs and
`≤ Cc²` otherwise; `g` is the gain from the distance of the survivors to the marked sites. -/
theorem cascade_mix {ι : Type*} [Fintype ι] (mk : ι → Prop) [DecidablePred mk]
    (T : Matrix Port Port ℂ) (hT : ∀ a b, T b a = T a b) {P : Port → ℝ}
    {t lam g Pm Cr C8 C8' CT CT' Cc Cf R Ks nB m : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hgt : t ^ (1 / 2 : ℝ) ≤ g) (hP : ∀ j, |P j| ≤ Pm) (hPm : 0 ≤ Pm) (hC : 1 ≤ Cr)
    (hC8 : 0 ≤ C8') (hC8g : C8' ^ 2 ≤ C8 ^ 2 * g) (hCT : 0 ≤ CT') (hCTt : CT' ^ 2 * t ≤ CT ^ 2)
    (hCf : 0 ≤ Cf) (hKs : 0 ≤ Ks) (hnB : 1 ≤ nB) (hm : 1 ≤ m)
    (hcol : ∀ z, ∑ i, TrialUpdates.entryF T i z ≤ Cr)
    (hent : ∀ a b, TrialUpdates.entryF T a b ≤ Cf * t) (S : Finset Port) (rep : ι → Port)
    (hinj : Function.Injective rep) (N VZ : Finset Port) (hN : ∀ i, rep i ∈ N) (hVN : VZ ⊆ N)
    (hentmk : ∀ a ∈ S, ∀ z, mk z → TrialUpdates.entryF T a (rep z) ≤ Cf * t * g)
    (c : ι → ι → ℂ)
    (hgram : ∀ i, Traces.OpNormLe
      (Matrix.diagonal (fun a => T a (rep i)) * T.map (starRingEnd ℂ)) C8')
    (hop : Traces.OpNormLe (T.map (starRingEnd ℂ)) CT')
    (hcany : ∀ z z', ‖c z z'‖ ^ 2 ≤ Cc ^ 2 * (lam ^ 2 / t))
    (hcunm : ∀ z z', ¬(mk z ∧ mk z') → ‖c z z'‖ ^ 2 ≤ Cc ^ 2)
    (hrow : ∀ z', ∀ a ∈ S, ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T (rep z') j‖ ≤ R)
    (hrowmk : ∀ z', mk z' → ∀ a ∈ S,
      ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T (rep z') j‖ ^ 2 ≤ R ^ 2 * g)
    (hnmk : (Fintype.card {z // mk z} : ℝ) ≤ nB) (hn : (Fintype.card ι : ℝ) ≤ m)
    (hV : (VZ.card : ℝ) ≤ m) (wsch : Port → Port → ℝ) (hsch0 : ∀ a, a ∉ S → ∀ j, wsch a j = 0)
    (hsch : ∀ a j, |wsch a j| ≤ Ks * ∑ z ∈ VZ, ∑ z' ∈ VZ,
      TrialUpdates.entryF T a z * TrialUpdates.entryF T j z') (f : Port → ℂ) :
    mixN t (lapOut (fun a j => linWeight T P S rep c a j +
        (if a ∈ S ∧ j ∈ S then P a * P j *
          ‖∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j‖ ^ 2 else 0) + wsch a j) f) ≤
      cascK Pm Cr C8 CT Cc Cf R Ks nB * (lam ^ 2 / t * g *
          TrialUpdates.localEnergyB (TrialUpdates.entryF T)
            (Finset.univ.image fun z : {z // mk z} => rep z.1) f +
        m ^ 7 * TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f) := by
  classical
  set F := TrialUpdates.entryF T with hFd
  have hF : ∀ i j, 0 ≤ F i j := fun _ _ => sq_nonneg _
  set N1 : Finset Port := Finset.univ.image fun z : {z // mk z} => rep z.1 with hN1
  set N2 : Finset Port := Finset.univ.image rep with hN2
  set B1 := TrialUpdates.localEnergyB F N1 f with hB1
  set B2 := TrialUpdates.localEnergyB F N f with hB2
  have hB1n : 0 ≤ B1 := localEnergyB_nonneg hF N1 f
  have hB2n : 0 ≤ B2 := localEnergyB_nonneg hF N f
  have hinj1 : Function.Injective fun z : {z // mk z} => rep z.1 :=
    fun x y h => Subtype.ext (hinj h)
  have hN1mem : ∀ z : {z // mk z}, rep z.1 ∈ N1 := fun z =>
    Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have hN2mem : ∀ z, rep z ∈ N2 := fun z => Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have hN2B : TrialUpdates.localEnergyB F N2 f ≤ B2 :=
    localEnergyB_mono hF (Finset.image_subset_iff.mpr fun i _ => hN i) f
  have ht0 := ht.le
  have ht32 : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' ht0 (by norm_num)]; norm_num
  have ht32g : t ^ (3 / 2 : ℝ) ≤ t * g := by rw [ht32]; exact mul_le_mul_of_nonneg_left hgt ht0
  have hCT32 : t ^ (3 / 2 : ℝ) * CT' ^ 2 ≤ CT ^ 2 * g := by
    rw [ht32]
    have h1 := mul_le_mul hCTt hgt (Real.rpow_nonneg ht0 _) (sq_nonneg CT)
    linarith
  set lt : ℝ := lam ^ 2 / t with hlt
  have hlt0 : 0 ≤ lt := by positivity
  have hltt : lt * t = lam ^ 2 := div_mul_cancel₀ _ ht.ne'
  have hl2 : lam ^ 2 ≤ 1 := pow_le_one₀ hlam0 hlam1
  have hm3 : m ^ 3 ≤ m ^ 7 := pow_le_pow_right₀ hm (by norm_num)
  have hm0 : 0 ≤ m := by linarith
  have hnB0 : 0 ≤ nB := by linarith
  have hCr0 : 0 ≤ Cr := by linarith
  have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ Fintype.card {z // mk z} := Nat.cast_nonneg _
  have hR2 : ∀ z', ∀ a ∈ S, ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T (rep z') j‖ ≤ |R| :=
    fun z' a ha => (hrow z' a ha).trans (le_abs_self R)
  -- the five pieces
  have hL1 : mixN t (lapOut (linWeight T P S (fun z : {z // mk z} => rep z.1)
      (fun z z' => c z.1 z'.1)) f) ≤ 24 * nB ^ 3 * Pm ^ 2 * Cr ^ 2 * Cc ^ 2 *
        (C8 ^ 2 * Pm ^ 2 + R ^ 2 + CT ^ 2 * Pm ^ 2) * (lt * g * B1) := by
    have h := linear_mix T hT (Λ := Cc ^ 2 * lt) (Γ := Cc ^ 2 * lt * (R ^ 2 * g)) ht0 hP hC hC8 hCT
      (by positivity) (by positivity) hcol S (fun z : {z // mk z} => rep z.1) hinj1 N1 hN1mem
      (fun z z' => c z.1 z'.1) (fun i => hgram i.1) hop (fun z z' => hcany z.1 z'.1)
      (fun _ _ => Real.sqrt (R ^ 2 * g))
      (fun _ z' a ha => Real.le_sqrt_of_sq_le (hrowmk z'.1 z'.2 a ha))
      (fun z z' => by
        rw [Real.sq_sqrt (by positivity)]
        exact mul_le_mul_of_nonneg_right (hcany z.1 z'.1) (by positivity)) f
    refine h.trans ?_
    have e1 : C8' ^ 2 * Pm ^ 2 * (Cc ^ 2 * lt) + Cc ^ 2 * lt * (R ^ 2 * g) +
        t ^ (3 / 2 : ℝ) * CT' ^ 2 * Pm ^ 2 * (Cc ^ 2 * lt) ≤
        Cc ^ 2 * (C8 ^ 2 * Pm ^ 2 + R ^ 2 + CT ^ 2 * Pm ^ 2) * (lt * g) := by
      have a1 := mul_le_mul_of_nonneg_right hC8g (show 0 ≤ Pm ^ 2 * (Cc ^ 2 * lt) by positivity)
      have a2 := mul_le_mul_of_nonneg_right hCT32 (show 0 ≤ Pm ^ 2 * (Cc ^ 2 * lt) by positivity)
      linarith
    have e2 : (Fintype.card {z // mk z} : ℝ) ^ 3 ≤ nB ^ 3 := pow_le_pow_left₀ hn10 hnmk 3
    have e3 := mul_le_mul e2 e1 (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_right e3 (show 0 ≤ 24 * Pm ^ 2 * Cr ^ 2 * B1 by positivity)
    linarith
  have hcr : ∀ z z', ‖(if mk z ∧ mk z' then (0 : ℂ) else c z z')‖ ^ 2 ≤ Cc ^ 2 := fun z z' => by
    split_ifs with hz
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
    · exact hcunm z z' hz
  have hL2 : mixN t (lapOut (linWeight T P S rep
      (fun z z' => if mk z ∧ mk z' then 0 else c z z')) f) ≤ 24 * nB ^ 3 * Pm ^ 2 * Cr ^ 2 *
        Cc ^ 2 * (C8 ^ 2 * Pm ^ 2 + R ^ 2 + CT ^ 2 * Pm ^ 2) * (m ^ 7 * B2) := by
    have h := linear_mix T hT (Λ := Cc ^ 2) (Γ := Cc ^ 2 * R ^ 2) ht0 hP hC hC8 hCT
      (by positivity) (by positivity) hcol S rep hinj N hN
      (fun z z' => if mk z ∧ mk z' then 0 else c z z') hgram hop hcr (fun _ _ => |R|)
      (fun _ z' a ha => hR2 z' a ha)
      (fun z z' => by rw [sq_abs]; exact mul_le_mul_of_nonneg_right (hcr z z') (sq_nonneg R)) f
    refine h.trans ?_
    have b1 : C8' ^ 2 ≤ C8 ^ 2 := hC8g.trans (mul_le_of_le_one_right (sq_nonneg _) hg1)
    have b2 : t ^ (3 / 2 : ℝ) * CT' ^ 2 ≤ CT ^ 2 :=
      hCT32.trans (mul_le_of_le_one_right (sq_nonneg _) hg1)
    have e1 : C8' ^ 2 * Pm ^ 2 * Cc ^ 2 + Cc ^ 2 * R ^ 2 +
        t ^ (3 / 2 : ℝ) * CT' ^ 2 * Pm ^ 2 * Cc ^ 2 ≤
        Cc ^ 2 * (C8 ^ 2 * Pm ^ 2 + R ^ 2 + CT ^ 2 * Pm ^ 2) := by
      have a1 := mul_le_mul_of_nonneg_right b1 (show 0 ≤ Pm ^ 2 * Cc ^ 2 by positivity)
      have a2 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ Pm ^ 2 * Cc ^ 2 by positivity)
      linarith
    have e2 : (Fintype.card ι : ℝ) ^ 3 ≤ nB ^ 3 * m ^ 7 :=
      ((pow_le_pow_left₀ hn0 hn 3).trans hm3).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hnB))
    have e3 := mul_le_mul e2 e1 (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_right e3 (show 0 ≤ 24 * Pm ^ 2 * Cr ^ 2 * B2 by positivity)
    linarith
  have hKQ : ∀ N0 : Finset Port, ∀ a j, 0 ≤ ∑ z ∈ N0, ∑ z' ∈ N0, F a z * F j z' :=
    fun N0 a j => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hF _ _) (hF _ _)
  set wq : Port → Port → ℝ := fun a j => if a ∈ S ∧ j ∈ S then P a * P j *
    ‖∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j‖ ^ 2 else 0 with hwq
  set K1 : ℝ := 2 * Pm ^ 2 * (nB ^ 2 * (Cc ^ 2 * lt)) with hK1
  set K2 : ℝ := 2 * Pm ^ 2 * (m ^ 2 * Cc ^ 2) with hK2
  have hK1n : 0 ≤ K1 := by positivity
  have hK2n : 0 ≤ K2 := by positivity
  have hwqb : ∀ a j, |wq a j| ≤ K1 * (∑ z ∈ N1, ∑ z' ∈ N1, F a z * F j z') +
      K2 * ∑ z ∈ N2, ∑ z' ∈ N2, F a z * F j z' := fun a j => by
    simp only [hwq]
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖∑ z : ι, ∑ z' : ι, _‖)]
      have hPP : |P a| * |P j| ≤ Pm ^ 2 := by
        rw [sq]; exact mul_le_mul (hP a) (hP j) (abs_nonneg _) hPm
      refine (mul_le_mul_of_nonneg_right hPP (sq_nonneg _)).trans ?_
      rw [sum_marked_split mk c (fun z => T a (rep z)) (fun z => T (rep z) j)]
      have h1 := sq_bridge_le T hT (fun z : {z // mk z} => rep z.1) hinj1
        (fun z z' => c z.1 z'.1) (fun z z' => hcany z.1 z'.1) N1 hN1mem a j
      have h2 := sq_bridge_le T hT rep hinj (fun z z' => if mk z ∧ mk z' then 0 else c z z')
        hcr N2 hN2mem a j
      have h1' := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hn10 hnmk 2) (show 0 ≤ Cc ^ 2 * lt by positivity)) (hKQ N1 a j))
      have h2' := h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hn0 hn 2) (sq_nonneg Cc)) (hKQ N2 a j))
      have h3 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      have h4 := mul_le_mul_of_nonneg_left ((h3 _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)))) (sq_nonneg Pm)
      refine h4.trans_eq ?_
      rw [hK1, hK2]; ring
    · rw [abs_zero]
      exact add_nonneg (mul_nonneg hK1n (hKQ N1 a j)) (mul_nonneg hK2n (hKQ N2 a j))
  obtain ⟨q1, q2, hq, hq1, hq2, hq0⟩ := exists_weight_split wq _ _
    (fun a j => mul_nonneg hK1n (hKQ N1 a j)) (fun a j => mul_nonneg hK2n (hKQ N2 a j)) hwqb
  have hwq0 : ∀ a, a ∉ S → ∀ j, wq a j = 0 := fun a ha j => by
    simp only [hwq]; exact ite_eq_right fun h => ha h.1
  have hQ1 : mixN t (lapOut q1 f) ≤ 24 * Pm ^ 4 * nB ^ 7 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) *
      (lt * g * B1) := by
    have h := bridge_mix hF ht0 hC hK1n (show 0 ≤ Cf * t * g by positivity) hcol N1 S
      (fun a ha z hz => by
        obtain ⟨z0, _, rfl⟩ := Finset.mem_image.mp hz
        exact hentmk a ha z0.1 z0.2) q1 (fun a ha j => (hq0 a j (hwq0 a ha j)).1) hq1 f
    refine h.trans ?_
    have hc1 : (N1.card : ℝ) ≤ nB :=
      le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)) hnmk
    have hc3 : (N1.card : ℝ) ^ 3 ≤ nB ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 3
    have e1 : Cf * t * g + t ^ (3 / 2 : ℝ) ≤ (Cf + 1) * (t * g) := by linarith
    have e2 := mul_le_mul e1 hc3 (by positivity) (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 6 * K1 ^ 2 * Cr ^ 4 * B1 by positivity)
    have e4 : (Cf + 1) * (t * g) * nB ^ 3 * (6 * K1 ^ 2 * Cr ^ 4 * B1) =
        24 * Pm ^ 4 * nB ^ 7 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) * (lt * g * B1) * (lt * t) := by
      rw [hK1]; ring
    rw [e4, hltt] at e3
    have e5 := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 24 * Pm ^ 4 * nB ^ 7 * Cr ^ 4 * Cc ^ 4 *
      (Cf + 1) * (lt * g * B1) by positivity)
    linarith
  have ht32' : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  have hCft : Cf * t + t ^ (3 / 2 : ℝ) ≤ Cf + 1 :=
    add_le_add (mul_le_of_le_one_right hCf ht1) ht32'
  have hQ2 : mixN t (lapOut q2 f) ≤ 24 * Pm ^ 4 * nB ^ 7 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) *
      (m ^ 7 * B2) := by
    have h := bridge_mix hF ht0 hC hK2n (show 0 ≤ Cf * t by positivity) hcol N2 S
      (fun a _ z _ => hent a z) q2 (fun a ha j => (hq0 a j (hwq0 a ha j)).2) hq2 f
    refine h.trans ?_
    have hc1 : (N2.card : ℝ) ≤ m :=
      le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)) hn
    have hc3 : (N2.card : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 3
    have e1 := mul_le_mul hc3 hN2B (localEnergyB_nonneg hF N2 f) (by positivity)
    have e2 := mul_le_mul hCft e1 (mul_nonneg (by positivity) (localEnergyB_nonneg hF N2 f))
      (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 6 * K2 ^ 2 * Cr ^ 4 by positivity)
    have e4 : (Cf + 1) * (m ^ 3 * B2) * (6 * K2 ^ 2 * Cr ^ 4) =
        24 * Pm ^ 4 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) * (m ^ 7 * B2) := by rw [hK2]; ring
    rw [e4] at e3
    have e5 := mul_le_mul_of_nonneg_right (one_le_pow₀ hnB : (1 : ℝ) ≤ nB ^ 7)
      (show 0 ≤ 24 * Pm ^ 4 * Cr ^ 4 * Cc ^ 4 * (Cf + 1) * (m ^ 7 * B2) by positivity)
    linarith
  have hSc : mixN t (lapOut wsch f) ≤ 6 * Ks ^ 2 * (Cf + 1) * Cr ^ 4 * (m ^ 7 * B2) := by
    have h := bridge_mix hF ht0 hC hKs (show 0 ≤ Cf * t by positivity) hcol VZ S
      (fun a _ z _ => hent a z) wsch hsch0 hsch f
    refine h.trans ?_
    have e1 : (VZ.card : ℝ) ^ 3 ≤ m ^ 7 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hV 3).trans hm3
    have e2 := mul_le_mul e1 (localEnergyB_mono hF hVN f) (localEnergyB_nonneg hF VZ f)
      (by positivity)
    have e3 := mul_le_mul hCft e2 (mul_nonneg (by positivity) (localEnergyB_nonneg hF VZ f))
      (by positivity)
    have e4 := mul_le_mul_of_nonneg_right e3 (show 0 ≤ 6 * Ks ^ 2 * Cr ^ 4 by positivity)
    linarith
  have hl12 := mixN_lapOut_add ht0 _ _ f hL1 hL2
  have hq12 := mixN_lapOut_add ht0 _ _ f hQ1 hQ2
  have h1 := mixN_lapOut_add ht0 _ _ f hl12 hq12
  have h2 := mixN_lapOut_add ht0 _ _ f h1 hSc
  have hw : (fun a j => linWeight T P S rep c a j + wq a j + wsch a j) = fun a j =>
      (linWeight T P S (fun z : {z // mk z} => rep z.1) (fun z z' => c z.1 z'.1) a j +
        linWeight T P S rep (fun z z' => if mk z ∧ mk z' then 0 else c z z') a j +
        (q1 a j + q2 a j)) + wsch a j := by
    funext a j; rw [linWeight_split mk, hq a j]
  rw [hw]
  refine h2.trans ?_
  have p1 : 0 ≤ 6 * Ks ^ 2 * (Cf + 1) * Cr ^ 4 * (m ^ 7 * B2) := by positivity
  have p2 : 0 ≤ 6 * Ks ^ 2 * (Cf + 1) * Cr ^ 4 * (lt * g * B1) := by positivity
  unfold cascK
  linarith

end

end Anderson3D.GapALCasc
