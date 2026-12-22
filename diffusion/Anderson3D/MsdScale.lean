import Anderson3D.MsdCut

/-!
# The weight `1 + (d / R)^p` as a sum of cuts

Moment proof, step 3. `rhoW d R p i j = 1 + (d i j / R)^p` for a metric `d` on a finite set.

* `rhoW_ok`: `WOk` with the constant `2^p`.
* `cutB`: the cuts `d(z, a) ≤ s`, `4 s ≤ d(z, b)` for all centres `z` and the scales `s = 2^k R`, with the set
  `d(z, x) ≤ 2 s` between them, and one trivial cut.
* `cutB_ok`, `rhoW_cuts`: they satisfy `CutSys.Ok`, and `rhoW` is bounded by their total weight, if the number of sites in
  a ball doubles in a controlled way at the scales in use.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight. -/
def rhoW (d : V → V → ℝ) (R : ℝ) (p : ℕ) (i j : V) : ℝ := 1 + (d i j / R) ^ p

/-- A metric (zero distance of different points is allowed). -/
structure Met (d : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ d i j
  self : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k

variable {d : V → V → ℝ} {R C D : ℝ} {p : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma rhoW_ok (hd : Met d) (hR : 0 < R) (hp : 1 ≤ p) (hC : 2 ^ p ≤ C) (hD : 0 ≤ D) : WOk (rhoW d R p) D C := by
  have h2 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have nn : ∀ i j, 0 ≤ (d i j / R) ^ p := fun i j => pow_nonneg (div_nonneg (hd.nn i j) hR.le) p
  refine ⟨h2.trans hC, fun i j => le_add_of_nonneg_right (nn i j), fun i j => by unfold rhoW; rw [hd.symm i j],
    fun i j k => ?_, fun i => ?_, hD⟩
  · have h3 : d i k / R ≤ d i j / R + d j k / R := by rw [← add_div]; exact div_le_div_of_nonneg_right (hd.tri i j k) hR.le
    have h4 := (pow_le_pow_left₀ (div_nonneg (hd.nn i k) hR.le) h3 p).trans
      (add_pow_le (div_nonneg (hd.nn i j) hR.le) (div_nonneg (hd.nn j k) hR.le) p)
    have h5 : (2 : ℝ) ^ (p - 1) ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (Nat.sub_le p 1)
    have h6 : (d i j / R) ^ p + (d j k / R) ^ p ≥ 0 := add_nonneg (nn i j) (nn j k)
    unfold rhoW
    calc _ ≤ 1 + 2 ^ p * ((d i j / R) ^ p + (d j k / R) ^ p) := by
          linarith [mul_le_mul_of_nonneg_right h5 h6]
      _ ≤ 2 ^ p * (1 + (d i j / R) ^ p + (1 + (d j k / R) ^ p)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by linarith)
  · unfold rhoW
    rw [hd.self, zero_div, zero_pow (by omega), add_zero]
    exact h2.trans hC

/-- The powers of the scales below `y`. -/
lemma sum_scales {y : ℝ} (hy : 0 ≤ y) (hp : 1 ≤ p) (n : ℕ) :
    ∑ k ∈ range n, (if (2 : ℝ) ^ k < y then ((2 : ℝ) ^ k) ^ p else 0) ≤ 2 * y ^ p := by
  have h2 : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
  have hB : ∀ n, ∑ k ∈ range n, (if (2 : ℝ) ^ k < y then ((2 : ℝ) ^ k) ^ p else 0) ≤ ((2 : ℝ) ^ n) ^ p := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ p := by positivity
      have h1 : (if (2 : ℝ) ^ n < y then ((2 : ℝ) ^ n) ^ p else 0) ≤ ((2 : ℝ) ^ n) ^ p := by
        split_ifs
        · exact le_rfl
        · exact h0
      have h3 : ((2 : ℝ) ^ (n + 1)) ^ p = ((2 : ℝ) ^ n) ^ p * 2 ^ p := by rw [pow_succ, mul_pow]
      rw [h3]
      nlinarith
  induction n with
  | zero => simpa using pow_nonneg hy p
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : (2 : ℝ) ^ n < y
    · rw [ite_eq_left h]
      have := pow_le_pow_left₀ (by positivity) h.le p
      linarith [hB n]
    · rw [ite_eq_right h, add_zero]; exact ih

/-- The cuts of the weight. `vs k` is the volume scale of a ball of radius `2^k R`. -/
def cutB (d : V → V → ℝ) (R : ℝ) (p n : ℕ) (vs : ℕ → ℝ) : CutSys V (Option (Fin n × V)) where
  w e := e.elim 1 fun kz => ((2 : ℝ) ^ (kz.1 : ℕ)) ^ p / vs kz.1
  φ e a := e.elim 1 fun kz => if d kz.2 a ≤ 2 ^ (kz.1 : ℕ) * R then 1 else 0
  ψ e b := e.elim 1 fun kz => if 4 * (2 ^ (kz.1 : ℕ) * R) ≤ d kz.2 b then 1 else 0
  S e := e.elim univ fun kz => univ.filter fun x => d kz.2 x ≤ 2 * (2 ^ (kz.1 : ℕ) * R)

/-- Volumes of balls at the scales in use. -/
structure Vol (d : V → V → ℝ) (R : ℝ) (n : ℕ) (vs : ℕ → ℝ) (Cv : ℝ) : Prop where
  pos : ∀ k < n, 0 < vs k
  lo : ∀ k < n, ∀ a, vs k ≤ ((univ.filter fun z => d z a ≤ 2 ^ k * R).card : ℝ)
  hi : ∀ k < n, ∀ a, ((univ.filter fun z => d z a ≤ 2 * (2 ^ k * R)).card : ℝ) ≤ Cv * vs k
  far : ∀ a b, d a b < 5 * (2 ^ n * R)

variable {n : ℕ} {vs : ℕ → ℝ} {Cv : ℝ}

omit [DecidableEq V] in
/-- A sum over scales and centres. The centres of one scale are in one ball, and there are none if the scale is above `y`. -/
lemma sum_cuts (hv : Vol d R n vs Cv) (hR : 0 < R) (hp : 1 ≤ p) (hCv : 0 ≤ Cv) (x : V) {y : ℝ} (hy : 0 ≤ y)
    {f : Fin n × V → ℝ} (hf1 : ∀ kz, f kz ≤ ((2 : ℝ) ^ (kz.1 : ℕ)) ^ p / vs kz.1)
    (hf : ∀ kz, ¬ (d kz.2 x ≤ 2 * (2 ^ (kz.1 : ℕ) * R) ∧ 2 ^ (kz.1 : ℕ) * R < y) → f kz = 0) :
    ∑ kz, f kz ≤ 2 * Cv * (y / R) ^ p := by
  have h1 : ∀ k : Fin n, ∑ z, f (k, z) ≤ Cv * (if (2 : ℝ) ^ (k : ℕ) < y / R then ((2 : ℝ) ^ (k : ℕ)) ^ p else 0) := fun k => by
    have hpos := hv.pos k k.2
    by_cases hk : (2 : ℝ) ^ (k : ℕ) < y / R
    · rw [ite_eq_left hk]
      have h0 : 0 ≤ ((2 : ℝ) ^ (k : ℕ)) ^ p / vs k := by positivity
      calc _ ≤ ∑ z, (if d z x ≤ 2 * (2 ^ (k : ℕ) * R) then ((2 : ℝ) ^ (k : ℕ)) ^ p / vs k else 0) := sum_le_sum fun z _ => by
            split_ifs with hz
            · exact hf1 (k, z)
            · exact (hf (k, z) fun h => hz h.1).le
        _ = (univ.filter fun z => d z x ≤ 2 * (2 ^ (k : ℕ) * R)).card * (((2 : ℝ) ^ (k : ℕ)) ^ p / vs k) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ Cv * vs k * (((2 : ℝ) ^ (k : ℕ)) ^ p / vs k) := mul_le_mul_of_nonneg_right (hv.hi k k.2 x) h0
        _ = _ := by field_simp
    · rw [ite_eq_right hk, mul_zero]
      refine (sum_eq_zero fun z _ => hf (k, z) fun h => hk ?_).le
      rw [lt_div_iff₀ hR]; exact h.2
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ k : Fin n, Cv * (if (2 : ℝ) ^ (k : ℕ) < y / R then ((2 : ℝ) ^ (k : ℕ)) ^ p else 0) := sum_le_sum fun k _ => h1 k
    _ = Cv * ∑ k ∈ range n, (if (2 : ℝ) ^ k < y / R then ((2 : ℝ) ^ k) ^ p else 0) := by
        rw [← mul_sum, Finset.sum_range (fun k => if (2 : ℝ) ^ k < y / R then ((2 : ℝ) ^ k) ^ p else 0)]
    _ ≤ Cv * (2 * (y / R) ^ p) := mul_le_mul_of_nonneg_left (sum_scales (div_nonneg hy hR.le) hp n) hCv
    _ = _ := by ring

section

variable (hd : Met d) (hv : Vol d R n vs Cv) (hR : 0 < R) (hp : 1 ≤ p) (hCv : 0 ≤ Cv) (hC : 1 + 2 * Cv ≤ C)
include hd hv hR hp hCv hC

theorem cutB_ok : (cutB d R p n vs).Ok (rhoW d R p) C := by
  have hC1 : 1 ≤ C := by linarith
  have w0 : ∀ kz : Fin n × V, 0 ≤ ((2 : ℝ) ^ (kz.1 : ℕ)) ^ p / vs kz.1 := fun kz =>
    div_nonneg (by positivity) (hv.pos _ kz.1.2).le
  have nn : ∀ i j, 0 ≤ (d i j / R) ^ p := fun i j => pow_nonneg (div_nonneg (hd.nn i j) hR.le) p
  have sR : ∀ k : ℕ, 0 < 2 ^ k * R := fun k => by positivity
  have fin : ∀ i j, 1 + 2 * Cv * (d i j / R) ^ p ≤ C * rhoW d R p i j := fun i j => by
    unfold rhoW
    nlinarith [nn i j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | kz)
    · exact zero_le_one
    · exact w0 kz
  · rintro (_ | kz) a
    · exact zero_le_one
    · simp only [cutB, Option.elim]; split_ifs <;> norm_num
  · rintro (_ | kz) a
    · exact zero_le_one
    · simp only [cutB, Option.elim]; split_ifs <;> norm_num
  · rintro (_ | kz) a
    · exact hC1
    · simp only [cutB, Option.elim]; split_ifs <;> linarith
  · rintro (_ | kz) a
    · exact hC1
    · simp only [cutB, Option.elim]; split_ifs <;> linarith
  · intro a b
    unfold CutSys.tot
    rw [Fintype.sum_option]
    refine le_trans (add_le_add (le_of_eq ?_) (sum_cuts hv hR hp hCv a (hd.nn a b) (fun kz => ?_) fun kz h => ?_)) (fin a b)
    · simp [cutB]
    · refine mul_le_of_le_one_right (w0 kz) ?_
      simp only [cutB, Option.elim]; split_ifs <;> norm_num
    · simp only [cutB, Option.elim]
      split_ifs with h1 h2
      · refine absurd ⟨by linarith [sR kz.1], ?_⟩ h
        have := hd.tri kz.2 a b
        linarith [sR kz.1]
      · simp
      · simp
      · simp
  · intro a x
    rw [Fintype.sum_option]
    refine le_trans (add_le_add (b := 0) (le_of_eq ?_)
      (sum_cuts hv hR hp hCv a (hd.nn a x) (fun kz => ?_) fun kz h => ?_)) (le_trans ?_ (fin a x))
    · simp [cutB]
    · split_ifs
      · exact w0 kz
      · refine mul_le_of_le_one_right (w0 kz) ?_
        simp only [cutB, Option.elim]; split_ifs <;> norm_num
    · simp only [cutB, Option.elim, mem_filter, mem_univ, true_and]
      split_ifs with h1 h2
      · rfl
      · refine absurd ⟨by linarith [sR kz.1], ?_⟩ h
        have := hd.tri kz.2 a x
        push Not at h1
        linarith
      · simp
    · linarith
  · intro x b
    rw [Fintype.sum_option]
    refine le_trans (add_le_add (le_of_eq ?_) (sum_cuts hv hR hp hCv x (hd.nn x b) (fun kz => ?_) fun kz h => ?_)) (fin x b)
    · simp [cutB]
    · split_ifs
      · refine mul_le_of_le_one_right (w0 kz) ?_
        simp only [cutB, Option.elim]; split_ifs <;> norm_num
      · exact w0 kz
    · simp only [cutB, Option.elim, mem_filter, mem_univ, true_and]
      split_ifs with h1 h2
      · refine absurd ⟨h1, ?_⟩ h
        have := hd.tri kz.2 x b
        linarith [sR kz.1]
      · simp
      · rfl

theorem cutB_low (hC' : 1 + 10 ^ p ≤ C) (a b : V) : rhoW d R p a b ≤ C * (cutB d R p n vs).tot a b := by
  have hC1 : 1 ≤ C := by linarith
  have w0 : ∀ kz : Fin n × V, 0 ≤ ((2 : ℝ) ^ (kz.1 : ℕ)) ^ p / vs kz.1 := fun kz =>
    div_nonneg (by positivity) (hv.pos _ kz.1.2).le
  have hterm : ∀ kz : Fin n × V, 0 ≤ (cutB d R p n vs).w (some kz) *
      ((cutB d R p n vs).φ (some kz) a * (cutB d R p n vs).ψ (some kz) b) := fun kz => by
    refine mul_nonneg (w0 kz) (mul_nonneg ?_ ?_) <;> (simp only [cutB, Option.elim]; split_ifs <;> norm_num)
  have e0 : (cutB d R p n vs).tot a b = 1 + ∑ kz : Fin n × V, (cutB d R p n vs).w (some kz) *
      ((cutB d R p n vs).φ (some kz) a * (cutB d R p n vs).ψ (some kz) b) := by
    unfold CutSys.tot; rw [Fintype.sum_option]; congr 1; simp [cutB]
  have h5 : (5 : ℝ) ^ p ≤ 10 ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
  rw [e0]
  by_cases hs : d a b < 5 * R
  · have h1 : (d a b / R) ^ p ≤ 5 ^ p := pow_le_pow_left₀ (div_nonneg (hd.nn a b) hR.le) (by rw [div_le_iff₀ hR]; exact hs.le) p
    have h2 : 0 ≤ ∑ kz : Fin n × V, (cutB d R p n vs).w (some kz) *
      ((cutB d R p n vs).φ (some kz) a * (cutB d R p n vs).ψ (some kz) b) := sum_nonneg fun kz _ => hterm kz
    unfold rhoW
    nlinarith
  · push Not at hs
    -- the scale of the distance
    obtain ⟨k, hkn, hk1, hk2⟩ : ∃ k < n, 5 * (2 ^ k * R) ≤ d a b ∧ d a b < 10 * (2 ^ k * R) := by
      have hex : ∃ m, d a b < 5 * (2 ^ m * R) := ⟨n, hv.far a b⟩
      classical
      set m := Nat.find hex with hm
      have h1 : d a b < 5 * (2 ^ m * R) := Nat.find_spec hex
      have h2 : m ≤ n := Nat.find_min' hex (hv.far a b)
      have h3 : m ≠ 0 := fun h0 => by rw [h0, pow_zero, one_mul] at h1; linarith
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h3
      have h4 : ¬ d a b < 5 * (2 ^ j * R) := Nat.find_min hex (by rw [← hm, hj]; exact Nat.lt_succ_self j)
      refine ⟨j, by omega, not_lt.1 h4, ?_⟩
      rw [hj, Nat.succ_eq_add_one, pow_succ] at h1
      linarith
    have hpos := hv.pos k hkn
    have sR : 0 < 2 ^ k * R := by positivity
    have h1 : ((2 : ℝ) ^ k) ^ p ≤ ∑ kz : Fin n × V, (cutB d R p n vs).w (some kz) *
        ((cutB d R p n vs).φ (some kz) a * (cutB d R p n vs).ψ (some kz) b) := by
      rw [Fintype.sum_prod_type]
      refine le_trans ?_ (single_le_sum (f := fun k' : Fin n => ∑ z, (cutB d R p n vs).w (some (k', z)) *
        ((cutB d R p n vs).φ (some (k', z)) a * (cutB d R p n vs).ψ (some (k', z)) b))
        (fun k' _ => sum_nonneg fun z _ => hterm (k', z)) (mem_univ (⟨k, hkn⟩ : Fin n)))
      calc _ = vs k * (((2 : ℝ) ^ k) ^ p / vs k) := by field_simp
        _ ≤ (univ.filter fun z => d z a ≤ 2 ^ k * R).card * (((2 : ℝ) ^ k) ^ p / vs k) :=
            mul_le_mul_of_nonneg_right (hv.lo k hkn a) (by positivity)
        _ = ∑ z, (if d z a ≤ 2 ^ k * R then ((2 : ℝ) ^ k) ^ p / vs k else 0) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun z _ => by
            simp only [cutB, Option.elim]
            split_ifs with h2 h3
            · simp
            · refine absurd ?_ h3
              have := hd.tri a z b
              rw [hd.symm a z] at this
              linarith
            · simp
            · simp
    have h3 : (d a b / R) ^ p ≤ 10 ^ p * ((2 : ℝ) ^ k) ^ p := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (div_nonneg (hd.nn a b) hR.le) ?_ p
      rw [div_le_iff₀ hR]; linarith
    unfold rhoW
    have h4 : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ p := by positivity
    calc _ ≤ 1 + 10 ^ p * ((2 : ℝ) ^ k) ^ p := by linarith
      _ ≤ C * (1 + ((2 : ℝ) ^ k) ^ p) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end

/-- A family of cuts with any finite index type gives `Cuts`. -/
lemma Cuts.of {E : Type*} [Fintype E] {ρ : V → V → ℝ} {Q : CutSys V E} (hQ : Q.Ok ρ C)
    (low : ∀ a b, ρ a b ≤ C * Q.tot a b) : Cuts ρ C := by
  classical
  set e := (Fintype.equivFin E).symm
  refine ⟨Fintype.card E, ⟨fun i => Q.w (e i), fun i => Q.φ (e i), fun i => Q.ψ (e i), fun i => Q.S (e i)⟩,
    ⟨fun i => hQ.w0 _, fun i => hQ.φ0 _, fun i => hQ.ψ0 _, fun i => hQ.φC _, fun i => hQ.ψC _, fun a b => ?_, fun a x => ?_,
      fun x b => ?_⟩, fun a b => ?_⟩
  · exact (Equiv.sum_comp e fun i => Q.w i * (Q.φ i a * Q.ψ i b)).trans_le (hQ.up a b)
  · exact (Equiv.sum_comp e fun i => if x ∈ Q.S i then 0 else Q.w i * Q.φ i a).trans_le (hQ.decl a x)
  · exact (Equiv.sum_comp e fun i => if x ∈ Q.S i then Q.w i * Q.ψ i b else 0).trans_le (hQ.decr x b)
  · exact (low a b).trans_eq (congrArg _ (Equiv.sum_comp e fun i => Q.w i * (Q.φ i a * Q.ψ i b)).symm)

theorem rhoW_cuts (hd : Met d) (hv : Vol d R n vs Cv) (hR : 0 < R) (hp : 1 ≤ p) (hCv : 0 ≤ Cv) (hC : 1 + 2 * Cv ≤ C)
    (hC' : 1 + 10 ^ p ≤ C) : Cuts (rhoW d R p) C :=
  Cuts.of (cutB_ok hd hv hR hp hCv hC) (cutB_low hd hv hR hp hCv hC hC')

end

end Anderson3D.Msd
