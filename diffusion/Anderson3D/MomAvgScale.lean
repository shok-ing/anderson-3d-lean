import Anderson3D.MomAvgFar
import Anderson3D.MomAvgNum

/-!
# Step 27: one scale of distances on one horizon

* `HorD`: the data of one horizon, free of the run: signs with weights `p`, seeds with weights `v`, the good samples, the mask,
  Theorem A as `EndAt` off a finite set of energies, the moments of the components and the probabilities of the bad events.
* `scale_mass`: the mass of the resolvent at distance more than `4 ⌈exp ℓ / √t⌉` is at most `Cf exp (-10 ℓ)` per site, for all
  scales `ℓ₀ ≤ ℓ ≤ 20 log (1 / t)`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix MeasureTheory AndersonTools.Traces
open Anderson3D.TraceBridge
open scoped BigOperators ComplexOrder

noncomputable section

open Classical in
/-- **Data of one horizon.** `T` is the mask, `Fb Y` and `Nb Y` are the bad events of a site for the radius `Y`: `Fb` is a
condition on the seeds alone. -/
structure HorD {L : ℕ} [NeZero L] (σ : ℝ) {Y : Type} [Fintype Y] (p : (Torus3D L → Bool) → ℝ) (v : Y → ℝ)
    (Good : (Torus3D L → Bool) × Y → Prop) (T : (Torus3D L → Bool) × Y → Torus3D L → Prop)
    (t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η : ℝ) (Y₀ r₀ : ℕ) (Fb : ℕ → Y → Torus3D L → Prop)
    (Nb : ℕ → (Torus3D L → Bool) → Y → Torus3D L → Prop) : Prop where
  hp : ∀ η, 0 ≤ p η
  hp1 : ∑ η, p η = 1
  hv : ∀ y, 0 ≤ v y
  hv1 : ∑ y, v y = 1
  ht : t = Real.exp (-Sg)
  hL : Real.exp (20 * Sg) ≤ L
  hend : ∃ F : Set ℝ, F.Finite ∧ ∀ r : ℕ, 2 ≤ r → 2 * (r : ℝ) ≤ K₀ * Sg ^ (1 - 1 / a) → ∀ e : ℝ, c₁ - δ < e → e < c₂ + δ → e ∉ F →
    EndAt (univ.filter Good) (fun ω => p ω.1 * v ω.2) (fun ω => torusHam3DOf L σ ω.1) (fun ω => offM (T ω)) t c C
      (fun x y => ((torusGeo L).d x y : ℝ)) r ((CA * (2 * r)) ^ (CA * (2 * r))) e
  hsm : ∀ ω, Good ω → ∀ i, 4 * C ^ 2 * (t * cSize (torusGeo L) (T ω) i) ≤ 1
  hsize : ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 * ∑ i, cSize (torusGeo L) (T ω) i ^ 612 ≤ Cm * Fintype.card (Torus3D L)
  hrad : ∀ ω, Good ω → ∀ x, compRad (torusGeo L) (T ω) x < r₀
  hr₀ : (r₀ : ℝ) ≤ Real.exp (Sg / 4)
  hFb : ∀ Z, Y₀ ≤ Z → ∀ x, ∑ y, v y * (if Fb Z y x then 1 else 0) ≤ 1 / 4
  hNb : ∀ Z, Y₀ ≤ Z → ∀ x, ∑ η', ∑ y, p η' * v y * (if Nb Z η' y x then 1 else 0) ≤ Cη * Real.exp (-(cη * (Z : ℝ) ^ η))
  hGd : ∑ η', ∑ y, p η' * v y * (if Good (η', y) then 0 else 1) ≤ Cη * Real.exp (-(200 * Sg))
  hFi : ∀ Z, Y₀ ≤ Z → ∀ η' y x, ¬ Fb Z y x → ¬ Nb Z η' y x → compRad (torusGeo L) (T (η', y)) x < Z

/-! ### Numbers -/

lemma big_exp {S : ℝ} (hS : 200 ≤ S) : 8 * (S + 3) ≤ Real.exp (S / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ S / 2)
  nlinarith

lemma ray_le {t S ℓ : ℝ} (ht : t = Real.exp (-S)) : Real.exp (ℓ + S / 2) = Real.exp ℓ / Real.sqrt t := by
  have h : Real.sqrt t = Real.exp (-S / 2) := by rw [ht, Real.exp_half]
  rw [h, ← Real.exp_sub]; congr 1; ring

lemma rho_facts {t S ℓ : ℝ} (ht : t = Real.exp (-S)) (hℓ : 0 ≤ ℓ) :
    Real.exp (S / 2) ≤ (⌈Real.exp ℓ / Real.sqrt t⌉₊ : ℝ) ∧ 2 / (⌈Real.exp ℓ / Real.sqrt t⌉₊ : ℝ) ≤ 2 * Real.exp (-ℓ) * Real.sqrt t := by
  have h1 := Nat.le_ceil (Real.exp ℓ / Real.sqrt t)
  have h0 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by rw [ht]; exact Real.exp_pos _)
  have h2 : 0 < Real.exp ℓ / Real.sqrt t := by positivity
  refine ⟨le_trans ?_ h1, ?_⟩
  · rw [← ray_le ht]; exact Real.exp_le_exp.2 (by linarith)
  · rw [div_le_iff₀ (h2.trans_le h1)]
    calc (2 : ℝ) = 2 * Real.exp (-ℓ) * Real.sqrt t * (Real.exp ℓ / Real.sqrt t) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma cost_one {K y : ℝ} (hK : 1 ≤ K) (hy : 1 ≤ y) {Z : ℕ} (hZ : (Z : ℝ) ≤ y + 1) :
    ((2 * (2 * (Z + 2) : ℕ) + 1) ^ 3 * K ^ (Z + 2)) * ((2 * (2 * (Z + 2) : ℕ) + 1) ^ 3 * K ^ (Z + 2)) ≤
      Real.exp ((8 * (12 + Real.log K) + 22) * y) := by
  have hl := Real.log_nonneg hK
  have h1 : ((2 * (2 * (Z + 2) : ℕ) + 1 : ℝ)) ^ 3 ≤ Real.exp (12 * (Z + 2)) := by
    have h := Real.add_one_le_exp (4 * ((Z : ℝ) + 2))
    have h2 := pow_le_pow_left₀ (by positivity) h 3
    rw [← Real.exp_nat_mul] at h2
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · push_cast; ring
    · congr 1; push_cast; ring
  have h2 : K ^ (Z + 2) = Real.exp ((Z + 2) * Real.log K) := by
    rw [show ((Z : ℝ) + 2) = ((Z + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have h3 : ((2 * (2 * (Z + 2) : ℕ) + 1 : ℝ)) ^ 3 * K ^ (Z + 2) ≤ Real.exp (12 * (Z + 2) + (Z + 2) * Real.log K) := by
    rw [Real.exp_add, h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  refine (mul_le_mul h3 h3 (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : (Z : ℝ) + 2 ≤ 4 * y := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hl]

lemma cost_two {t S : ℝ} (ht : t = Real.exp (-S)) (hS : 200 ≤ S) {r₀ : ℕ} (hr : (r₀ : ℝ) ≤ Real.exp (S / 4)) :
    ((2 * (r₀ + 1 : ℕ) + 1) ^ 3 * (1 + t⁻¹ * 6)) * ((2 * (r₀ + 1 : ℕ) + 1) ^ 3 * (1 + t⁻¹ * 6)) ≤ Real.exp (22 * S) ∧
      4 * ((r₀ : ℝ) + 1) ≤ Real.exp (S / 2) := by
  set u := Real.exp (S / 4) with hu
  have hu8 : 8 ≤ u := by linarith [Real.add_one_le_exp (S / 4)]
  have e2 : Real.exp (S / 2) = u ^ 2 := by rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : t⁻¹ = u ^ 4 := by rw [ht, ← Real.exp_neg, hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e8 : Real.exp (22 * S) = u ^ 88 := by rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu1 : 1 ≤ u := by linarith
  refine ⟨?_, by rw [e2]; nlinarith⟩
  have h1 : ((2 * (r₀ + 1 : ℕ) + 1 : ℝ)) ^ 3 ≤ (u ^ 2) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    push_cast; nlinarith
  have h2 : 1 + t⁻¹ * 6 ≤ u ^ 5 := by
    rw [e4]
    have h3 : 1 ≤ u ^ 4 := one_le_pow₀ hu1
    have h4 : u ^ 5 = u ^ 4 * u := by ring
    rw [h4]; nlinarith
  have h0 : 0 ≤ 1 + t⁻¹ * 6 := by rw [e4]; positivity
  have h3 : ((2 * (r₀ + 1 : ℕ) + 1 : ℝ)) ^ 3 * (1 + t⁻¹ * 6) ≤ u ^ 11 := by
    refine (mul_le_mul h1 h2 h0 (by positivity)).trans (le_of_eq (by ring))
  rw [e8]
  refine (mul_le_mul h3 h3 (by positivity) (by positivity)).trans ?_
  rw [← pow_add]; exact pow_le_pow_right₀ hu1 (by norm_num)

lemma tail_num {cη η a ℓ : ℝ} (hcη : 0 < cη) (hη : 0 < η) (haη : 2 ≤ a * η) (hℓ : 1 ≤ ℓ) {z : ℝ} (hz : ℓ ^ a ≤ z) :
    Real.exp (-(cη * z ^ η)) ≤ Real.exp (25 / cη) * Real.exp (-(10 * ℓ)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ℓ ^ 2 ≤ z ^ η := by
    calc ℓ ^ 2 = ℓ ^ (2 : ℝ) := (Real.rpow_two ℓ).symm
      _ ≤ ℓ ^ (a * η) := Real.rpow_le_rpow_of_exponent_le hℓ haη
      _ = (ℓ ^ a) ^ η := Real.rpow_mul (by linarith) _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hz hη.le
  have h2 := mul_le_mul_of_nonneg_left h1 hcη.le
  have h3 : 0 ≤ (cη * ℓ - 5) ^ 2 / cη := by positivity
  have h4 : (cη * ℓ - 5) ^ 2 / cη = cη * ℓ ^ 2 - 10 * ℓ + 25 / cη := by field_simp; ring
  linarith

/-! ### One scale -/

set_option maxHeartbeats 1000000 in
/-- **The bound for one scale of distances.** -/
theorem scale_mass (σ : ℝ) {c C Cm δ c₁ c₂ a Cη cη η : ℝ} (hc : 0 < c) (hcl : c ≤ 1) (hC1 : 1 ≤ C) (hCm : 0 ≤ Cm) (hδ : 0 < δ)
    (h12 : c₁ ≤ c₂) (ha : 1 ≤ a) (hCη : 0 ≤ Cη) (hcη : 0 < cη) (hη : 0 < η) (haη : 2 ≤ a * η) (Y₀ : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ CA : ℝ, 1 ≤ CA → ∃ ℓ₀ S₀ Cf : ℝ, 1 ≤ ℓ₀ ∧ 200 ≤ S₀ ∧ 0 ≤ Cf ∧
      ∀ {L : ℕ} [NeZero L] {Y : Type} [Fintype Y] {p : (Torus3D L → Bool) → ℝ} {v : Y → ℝ}
        {Good : (Torus3D L → Bool) × Y → Prop} {T : (Torus3D L → Bool) × Y → Torus3D L → Prop} {t Sg : ℝ} {r₀ : ℕ}
        {Fb : ℕ → Y → Torus3D L → Prop} {Nb : ℕ → (Torus3D L → Bool) → Y → Torus3D L → Prop},
        HorD σ p v Good T t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η Y₀ r₀ Fb Nb → S₀ ≤ Sg → ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → ℓ ≤ 20 * Sg →
        ∑ η', p η' * ∑ x, ∑ l, (if 4 * ⌈Real.exp ℓ / Real.sqrt t⌉₊ < (torusGeo L).d x l then
          ∫ E in Set.Icc c₁ c₂, t * ‖rz σ η' t E x l‖ ^ 2 else 0) ≤ Cf * Real.exp (-(10 * ℓ)) * Fintype.card (Torus3D L) := by
  classical
  set K : ℝ := |σ| + (|c₁| + |c₂|) + 6 with hK
  have hK1 : 1 ≤ K := by have := abs_nonneg σ; have := abs_nonneg c₁; have := abs_nonneg c₂; linarith
  set C3 : ℝ := 8 * (12 + Real.log K) + 22 with hC3
  have hC30 : 22 ≤ C3 := by have := Real.log_nonneg hK1; linarith
  obtain ⟨K₀, hK0, hpar⟩ := exists_params (h₀ := 6) (aκ := 2) (C3 := C3) hc hC1 hCm (by norm_num) (by linarith) ha hδ
  refine ⟨K₀, hK0, fun CA hCA => ?_⟩
  obtain ⟨ℓ₀, S₀, hℓ0, hS0, hpar⟩ := hpar CA hCA
  refine ⟨max ℓ₀ Y₀, max S₀ 200, 4 * colC * ((c₂ - c₁) + Real.pi) + 6 * Real.pi * (Cη * (1 + Real.exp (25 / cη))),
    hℓ0.trans (le_max_left _ _), le_max_right _ _, by
      have := colC_pos; have := Real.pi_pos; have : 0 ≤ c₂ - c₁ := by linarith
      positivity, ?_⟩
  intro L _ Y _ p v Good T t Sg r₀ Fb Nb hD hSg ℓ hℓ hℓS
  have hSg1 : S₀ ≤ Sg := (le_max_left _ _).trans hSg
  have hSg2 : 200 ≤ Sg := (le_max_right _ _).trans hSg
  have hℓ1 : ℓ₀ ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ2 : (Y₀ : ℝ) ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ3 : 1 ≤ ℓ := hℓ0.trans hℓ1
  have ht := hD.ht
  have ht0 : 0 < t := by rw [ht]; exact Real.exp_pos _
  have ht1 : t ≤ 1 := by rw [ht]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨hρ1, hρ2⟩ := rho_facts ht (by linarith : 0 ≤ ℓ)
  set ρ : ℕ := ⌈Real.exp ℓ / Real.sqrt t⌉₊ with hρ
  have hbig := big_exp hSg2
  have hρ0 : 1 ≤ ρ := by
    have h : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast h
  have hLb : 8 * (Sg + 3) ≤ L := hbig.trans ((Real.exp_le_exp.2 (by linarith)).trans hD.hL)
  have hq : ∀ ω : (Torus3D L → Bool) × Y, 0 ≤ p ω.1 * v ω.2 := fun ω => mul_nonneg (hD.hp _) (hD.hv _)
  have hq1 : ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hq ω).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hD.hv1, mul_one, hD.hp1]
  -- the averages of steps 24 to 26 for a cost `exp (C3 y)`
  have hHB : ∀ y : ℝ, ℓ / 20 ≤ y → 1 ≤ y → y ≤ Sg → y ≤ ℓ ^ a →
      HBound (univ.filter Good) (fun ω => p ω.1 * v ω.2) (fun ω => torusHam3DOf L σ ω.1) (fun ω => offM (T ω)) t c₁ c₂
        (Real.exp (C3 * y)) (2 * Real.exp (-ℓ)) (Real.exp (-(10 * ℓ))) := by
    intro y y1 y2 y3 y4 E hE Δ I J h1 h2 h3
    obtain ⟨r, N, D, lam, h, M, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hpar ℓ Sg y hℓ1 hSg1 hℓS y1 y2 y3 y4
    obtain ⟨F, hF, hend⟩ := hD.hend
    have hend' := hend r n1 n2
    have key := height_avg (univ.filter Good) hq hq1 (fun ω => ham_herm (σ := σ) ω.1)
      (fun ω _ => clus_comp (G := torusGeo L) (T := T ω) (ham_edge (σ := σ) ω.1) (ham_row (σ := σ) ω.1)) hc hcl ht0 ht1 hC1
      (by norm_num) (fun ω hω => hD.hsm ω (mem_filter.1 hω).2) (d := fun x y => ((torusGeo L).d x y : ℝ))
      (A := (CA * (2 * r)) ^ (CA * (2 * r))) (by positivity) hCm r (E := E) hδ hF
      (fun e he heF => hend' e (by linarith [(abs_lt.1 he).1, hE.1]) (by linarith [(abs_lt.1 he).2, hE.2]) heF) hD.hsize
      (Δ := Δ) (κ := 2 * Real.exp (-ℓ)) (by positivity) h1 h2 h3 n3 n4 n5 n6 (S := Real.exp (C3 * y)) (Real.exp_pos _).le D N
    refine key.trans ?_
    rw [← ht] at n7
    refine add_le_add (mul_le_mul_of_nonneg_right n7 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right n8 ?_)
    exact sum_nonneg fun ω _ => mul_nonneg (hq ω) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  -- probabilities
  set ν : ℝ := Cη * (1 + Real.exp (25 / cη)) * Real.exp (-(10 * ℓ)) with hν
  have hν1 : Cη * Real.exp (-(200 * Sg)) ≤ ν := by
    have h1 : Real.exp (-(200 * Sg)) ≤ Real.exp (-(10 * ℓ)) := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_pos (25 / cη)
    have h3 := Real.exp_pos (-(10 * ℓ))
    rw [hν, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCη
    nlinarith
  have hfin : (4 * colC * ((c₂ - c₁) + Real.pi) * Real.exp (-(10 * ℓ)) + 6 * Real.pi * ν) * Fintype.card (Torus3D L) =
      (4 * colC * ((c₂ - c₁) + Real.pi) + 6 * Real.pi * (Cη * (1 + Real.exp (25 / cη)))) * Real.exp (-(10 * ℓ)) *
        Fintype.card (Torus3D L) := by rw [hν]; ring
  rw [← hfin]
  have hEK : ∀ E ∈ Set.Icc c₁ c₂, |σ| + |E| + |t| + 5 ≤ K := fun E hE => by
    have h1 : |E| ≤ |c₁| + |c₂| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le c₁, hE.1, abs_nonneg c₂]
      · linarith [le_abs_self c₂, hE.2, abs_nonneg c₁]
    rw [abs_of_pos ht0]; linarith
  have hℓa : ℓ ≤ ℓ ^ a := by
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hℓ3 ha
  by_cases hcase : ℓ ^ a ≤ Sg
  · -- short components, long scale of energies
    set Z : ℕ := ⌈ℓ ^ a⌉₊ with hZ
    have z1 : ℓ ^ a ≤ Z := Nat.le_ceil _
    have z2 : (Z : ℝ) ≤ ℓ ^ a + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have z3 : Y₀ ≤ Z := by
      have h : (Y₀ : ℝ) ≤ Z := by linarith
      exact_mod_cast h
    have hw : 4 * (2 * (Z + 2)) ≤ ρ := by
      have h : (4 * (2 * (Z + 2)) : ℝ) ≤ ρ := by linarith
      exact_mod_cast h
    have hL2 : 2 * (Z + 2) ≤ L := by
      have h : (2 * (Z + 2) : ℝ) ≤ L := by linarith
      exact_mod_cast h
    exact far_mass (Good := Good) (P := fun ω => offM (T ω)) (F := fun ω => fineS (T ω) Z) (ν := ν) (B := (2 * (2 * (Z + 2) : ℕ) + 1) ^ 3 * K ^ (Z + 2)) hD.hp hD.hp1 hD.hv hD.hv1 ht0 h12 (Real.exp_pos _).le
      (by positivity) (cost_one hK1 (by linarith) z2) (hHB (ℓ ^ a) (by linarith) (by linarith) hcase le_rfl) hρ0 hw hρ2
      (fun ω _ E hE => local_rec (T ω) hL2 ω.1 E t (rz_inv ω.1 ht0 E) (hEK E hE)) (hD.hFb Z z3)
      (fun x => (hD.hNb Z z3 x).trans (by
        have h1 := mul_le_mul_of_nonneg_left (tail_num hcη hη haη hℓ3 z1) hCη
        have h3 := mul_nonneg hCη (Real.exp_pos (-(10 * ℓ))).le
        rw [hν]; linarith))
      (hD.hGd.trans hν1) (fun η' y x _ h1 h2 => mem_filter.2 ⟨mem_univ _, hD.hFi Z z3 η' y x h1 h2⟩)
  · -- all components
    push Not at hcase
    obtain ⟨g1, g2⟩ := cost_two ht hSg2 hD.hr₀
    have hw : 4 * (r₀ + 1) ≤ ρ := by
      have h : (4 * (r₀ + 1) : ℝ) ≤ ρ := by linarith
      exact_mod_cast h
    have hent : ∀ η' E x l, ‖rz σ η' t E x l‖ ≤ t⁻¹ := fun η' E x l => by
      have h1 := HeatScores.norm_entry_le_of_opNormLe (rz_op (L := L) (σ := σ) η' ht0 E) x l
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at h1
      rw [← one_div, le_div_iff₀ ht0]; linarith
    exact far_mass (Good := Good) (P := fun ω => offM (T ω)) (F := fun _ => univ) (ν := ν) (B := (2 * (r₀ + 1 : ℕ) + 1) ^ 3 * (1 + t⁻¹ * 6)) hD.hp hD.hp1 hD.hv hD.hv1 ht0 h12
      (Real.exp_pos _).le (by positivity) (g1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC30 (by linarith))))
      (hHB Sg (by linarith) (by linarith) le_rfl hcase.le) hρ0 hw hρ2
      (fun ω hω E _ => ⟨_, local_comm (G := torusGeo L) (ham_edge (σ := σ) ω.1) (ham_row (σ := σ) ω.1) (rz_inv ω.1 ht0 E) (rz_inv' ω.1 ht0 E)
        (hent ω.1 E) (hD.hrad ω hω)⟩) (Fb := fun _ _ => False) (Nb := fun _ _ _ => False)
      (fun x => by simp) (fun x => by simp only [ite_false, mul_zero, sum_const_zero]; positivity)
      (hD.hGd.trans hν1) (fun _ _ x _ _ _ => mem_univ x)

end

end Anderson3D.Msd
