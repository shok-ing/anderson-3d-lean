import Anderson3D.DensHorizon
import Anderson3D.DensRows

/-!
# Site densities: the finished run is an instance of the interface

`Rows.exists_runSeq` : for every `R : Rows k` and every small `σ` there is a `RunSeq σ u v` on the band interval
`(u, v)`, made of the horizons `hz` of the run. `exists_runSeq` : the same for the finished proof, without hypotheses.
So the clauses of `RunSeq` can be satisfied together.
-/

namespace Anderson3D.Dens

open scoped BigOperators ENNReal
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Stage0Discharge Anderson3D.Operator
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.TraceBridge
open AndersonTools

noncomputable section

section Tail

variable (L : ℕ) [NeZero L] (σ : ℝ) {t : ℝ} (ht : 0 < t)

include ht in
lemma qT_nonneg (η : Torus3D L → Bool) (i : Torus3D L) (E : ℝ) : 0 ≤ qT L σ t η i E := by
  unfold qT; rw [torusRes3DOf_eq_torusRes3D]
  exact torusRes3D_diag_im_nonneg L σ (extendTorus L η) (by simp [ht]) i

include ht in
lemma qT_continuous (η : Torus3D L → Bool) (i : Torus3D L) : Continuous (qT L σ t η i) := by
  have h : qT L σ t η i =
      fun E : ℝ => (torusRes3D L σ (extendTorus L η) ((E : ℂ) + Complex.I * (t : ℂ)) i i).im :=
    funext fun E => by unfold qT; rw [torusRes3DOf_eq_torusRes3D]
  rw [h]; exact torusRes3D_diag_im_continuous L σ (extendTorus L η) ht i

include ht in
lemma qT_integrableOn (η : Torus3D L → Bool) (i : Torus3D L) (u v : ℝ) :
    IntegrableOn (qT L σ t η i) (Ioo u v) volume :=
  (qT_continuous L σ ht η i).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

include ht in
lemma qT_setIntegral_le (η : Torus3D L → Bool) (i : Torus3D L) {u v : ℝ} (huv : u ≤ v) :
    ∫ E in Ioo u v, qT L σ t η i E ≤ Real.pi := by
  have h : qT L σ t η i =
      fun E : ℝ => (torusRes3D L σ (extendTorus L η) ((E : ℂ) + Complex.I * (t : ℂ)) i i).im :=
    funext fun E => by unfold qT; rw [torusRes3DOf_eq_torusRes3D]
  rw [h]; exact torusRes3D_diag_im_setIntegral_le_pi L σ (extendTorus L η) ht huv i

include ht in
/-- The level tail in the form of the interface. -/
lemma signE_tail {u v K δ : ℝ} (hδ : 0 ≤ δ) (i : Torus3D L)
    (h : ∫⁻ ω, (∫⁻ E in Ioo u v, ENNReal.ofReal
        (if K < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) i i).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) i i).im else 0) ∂volume)
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal δ) :
    signE L (fun η => ∫ E in Ioo u v, if K < qT L σ t η i E then qT L σ t η i E else 0) ≤ δ := by
  set f : (Torus3D L → Bool) → ℝ := fun η => ∫ E in Ioo u v, if K < qT L σ t η i E then qT L σ t η i E else 0
  have hnn : ∀ η E, 0 ≤ (if K < qT L σ t η i E then qT L σ t η i E else 0) := fun η E => by
    split_ifs
    · exact qT_nonneg L σ ht η i E
    · exact le_rfl
  have hint : ∀ η, IntegrableOn (fun E => if K < qT L σ t η i E then qT L σ t η i E else 0) (Ioo u v) volume :=
    fun η => Integrable.mono (qT_integrableOn L σ ht η i u v)
      (Measurable.ite (measurableSet_lt measurable_const (qT_continuous L σ ht η i).measurable)
        (qT_continuous L σ ht η i).measurable measurable_const).aestronglyMeasurable
      (ae_of_all _ fun E => by
        rw [Real.norm_of_nonneg (hnn η E), Real.norm_of_nonneg (qT_nonneg L σ ht η i E)]
        split_ifs
        · exact le_rfl
        · exact qT_nonneg L σ ht η i E)
  have hin : ∀ ω : Config3D, ∫⁻ E in Ioo u v, ENNReal.ofReal
      (if K < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) i i).im
        then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) i i).im else 0) ∂volume =
      ENNReal.ofReal (f (restrictTorus L ω)) := fun ω => by
    exact (ofReal_integral_eq_lintegral_ofReal (hint (restrictTorus L ω)) (ae_of_all _ (hnn _))).symm
  simp_rw [hin] at h
  rw [lintegral_ofReal_comp_restrictTorus L f fun η => integral_nonneg (hnn η)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hδ).mp h

end Tail

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- The frozen stage of a path length, the same for all disorders, horizons and volumes. -/
lemma exists_stage {co cc : ℝ} (hco : 0 < co) (hcc : 0 < cc) {l : ℕ} (hl : 1 ≤ l) :
    ∃ j : ℕ, ∀ z : Hz k, (∀ i, j < i → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l) ∧
      freezeErr z j ≤ 1 / l := by
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  by_cases hne : Nonempty (Hz k)
  swap
  · exact ⟨0, fun z => absurd ⟨z⟩ hne⟩
  obtain ⟨z₀⟩ := hne
  have hr0 : 0 ≤ sumRho k := by unfold sumRho; positivity
  have hr1 : sumRho k < 1 := sumRho_lt_one k
  have h1 : Tendsto (fun j => freezeErr z₀ j) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => sumRho k ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h3 := ((h2.const_mul (stepK k / (1 - sumRho k))).add
      ((h2.const_mul 8).div_const (z₀.P.c_r ^ 2 * z₀.P.c_κ ^ 2))).const_mul (freezeK z₀.P)
    simpa [freezeErr] using h3
  have h2 : Tendsto (fun j : ℕ => k.q ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le k.hq_lt1
  have p1 : 0 < thOrd co l := Real.rpow_pos_of_pos (div_pos hco hl0) _
  have p2 : 0 < thClr cc l := Real.rpow_pos_of_pos (div_pos hcc hl0) _
  obtain ⟨j, e1, e2, e3⟩ := ((h1.eventually_le_const (one_div_pos.mpr hl0)).and
    ((h2.eventually_le_const p1).and (h2.eventually_le_const p2))).exists
  refine ⟨j, fun z => ⟨fun i hi => ?_, e1⟩⟩
  have h4 : z.H.clock i ≤ k.q ^ j := by
    have h5 : z.H.clock 0 ≤ 1 := z.H.ht0_le1
    have h6 : Replay.lambdaSq z.P.σ z.P.q z.H.m ≤ 1 := by
      have h7 : z.H.clock 0 = Replay.lambdaSq z.P.σ z.P.q z.H.m := by
        change Replay.lambdaSq z.P.σ z.P.q z.H.m * z.P.q ^ 0 = _
        rw [pow_zero, mul_one]
      rwa [h7] at h5
    calc z.H.clock i = Replay.lambdaSq z.P.σ z.P.q z.H.m * k.q ^ i := rfl
      _ ≤ 1 * k.q ^ i := mul_le_mul_of_nonneg_right h6 (pow_nonneg hq0.le _)
      _ = k.q ^ i := one_mul _
      _ ≤ k.q ^ j := pow_le_pow_of_le_one hq0.le k.hq_lt1.le hi.le
  exact ⟨h4.trans e2, h4.trans e3⟩

lemma log_tendsto {t : ℕ → ℝ} (ht : ∀ m, 0 < t m) (h0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun m => Real.log (1 / t m)) atTop atTop := by
  have h1 : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun m => ht m⟩
  have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h2.congr fun m => ?_
  simp [Real.log_inv]

/-- **The finished run is an instance of the interface**, along a sequence of horizons with all the properties of
`exists_horizons` (so that statements about `RunSeq` and statements about horizons apply to the same sequence). -/
theorem Rows.exists_runSeq_horizons (R : Rows k) {t₁ : ℝ} (ht₁ : 0 < t₁) (kf : Factor) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ (F : RunSeq σ (bandU a b) (bandV a b)) (zs : ℕ → Hz k)
      (co cc : ℝ) (J : ℕ → ℕ), (F.L = (fun m => (zs m).H.L) ∧
        F.t = (fun m => (zs m).H.clock (zs m).H.m) ∧ HEq F.run (fun m => R.hz co cc J (zs m))) ∧
      (∀ m, (zs m).σ = σ) ∧ (∀ m, (zs m).H.clock 0 ≤ t₁) ∧ (∀ m, PrecSmall (zs m).P (zs m).H) ∧
      (∀ m, ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ) ≤ ((zs m).H.L : ℝ)) ∧
      (∀ m, ((zs m).H.L : ℝ) ≤ 4 * ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ)) ∧
      Tendsto (fun m => (zs m).H.m) atTop atTop ∧
      Tendsto (fun m => (zs m).H.clock (zs m).H.m) atTop (𝓝 0) := by
  classical
  have hband := bandUV_spec ha hab hb
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  obtain ⟨σ₁, hσ₁, hT⟩ := exists_tailSeq ha hab hb R.fam
  obtain ⟨t₀, C_V, C_Y, c_Y, ζ, θ, ht₀, hCV, hCY, hcY, hζ, hθ, hMB⟩ := exists_maskBounds ha hab hb R.fam
  obtain ⟨p, hp, hprec⟩ := exists_prec k
  have hs0 : 0 < min p (min t₀ t₁) := lt_min hp (lt_min ht₀ ht₁)
  refine ⟨min σ₁ (Real.sqrt (min p (min t₀ t₁)) / 2), lt_min hσ₁ (by positivity), fun σ hσ0 hσ => ?_⟩
  have h4s : 4 * σ ^ 2 ≤ min p (min t₀ t₁) := by
    have h1 : 2 * σ ≤ Real.sqrt (min p (min t₀ t₁)) := by linarith [hσ.trans_le (min_le_right _ _)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [Real.sq_sqrt hs0.le] at h2; linarith
  obtain ⟨hσlt, h41, h40, m₀, hm, htp, ht1, ht0, -, hLle, hcut, K, c₁, D, c_D, ζ', θ', n₀, hK, hc₁, -, hcD, hζ', hθ',
    htail⟩ := hT σ hσ0 (hσ.trans_le (min_le_left _ _))
  let zs : ℕ → Hz k := fun m => mkHz k σ hσ0 hσlt h41 h40 (m₀ + m) (hm m).1 (hm m).2 kf
  let t : ℕ → ℝ := fun m => (zs m).H.clock (zs m).H.m
  have hc0 : ∀ m, (zs m).H.clock 0 ≤ min p (min t₀ t₁) := fun m => (mkHz_clock0 _ _ _ _ _ _ _ _ _).trans h4s
  have hpr : ∀ m, PrecSmall (zs m).P (zs m).H := fun m => hprec _ ((hc0 m).trans (min_le_left _ _))
  let co : ℝ := R.fam.c_ord_cut
  let cc : ℝ := R.fam.c_clr_cut
  have hM : ∀ m, MaskBounds (R.inp (zs m)) (R.geo (zs m)) co cc C_V C_Y c_Y ζ θ := fun m =>
    hMB σ hσ0 hσlt (zs m).H (zs m).ht0 ((hc0 m).trans ((min_le_right _ _).trans (min_le_left _ _))) (hLle m)
  have hJ : ∀ l : ℕ, ∃ j : ℕ, 1 ≤ l → ∀ z : Hz k,
      (∀ i, j < i → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l) ∧ freezeErr z j ≤ 1 / l := fun l => by
    by_cases hl : 1 ≤ l
    · obtain ⟨j, hj⟩ := exists_stage (k := k) (co := co) (cc := cc) R.fam.hcord_pos R.fam.hcclr_pos hl
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose J hJ using hJ
  have hmt : Tendsto (fun m => (zs m).H.m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m m₀) tendsto_id
  have ht0' : Tendsto t atTop (𝓝 0) := ht0
  have htp' : ∀ m, 0 < t m := htp
  have hlog := log_tendsto htp' ht0'
  have hck : 0 < (zs 0).P.c_κ := (zs 0).P.hcκ_pos
  have hcr : 0 < (zs 0).P.c_r := (zs 0).P.hcr_pos
  have hCr : 0 ≤ (zs 0).P.C_r := hcr.le.trans (zs 0).P.hcr_le
  have hpow : ∀ x : ℝ, 0 < x → Tendsto (fun m => t m ^ x) atTop (𝓝 0) := fun x hx => by
    have h := ht0'.rpow_const (p := x) (Or.inr hx.le)
    rwa [Real.zero_rpow hx.ne'] at h
  let F : RunSeq σ (bandU a b) (bandV a b) :=
    { L := fun m => (zs m).H.L
      nz := fun m => inferInstance
      t := t
      run := fun m => R.hz co cc J (zs m)
      c_W := (zs 0).P.c_r / 2
      C_W := max (2 * (zs 0).P.C_r) (2 / (zs 0).P.c_κ)
      C_U := 2 * (zs 0).P.C_U
      C_V := C_V
      C_Y := C_Y
      c_Y := c_Y
      ζ := ζ
      θ := θ
      T := fun l => Nat.ceil (cellMax k σ (J l))
      c_W_pos := by positivity
      C_W_nn := le_max_of_le_left (by positivity)
      C_U_nn := mul_nonneg zero_le_two (zs 0).P.hCU_nonneg
      C_V_nn := hCV
      C_Y_nn := hCY
      c_Y_pos := hcY
      ζ_pos := hζ
      θ_pos := hθ
      L_ge := fun m => sideOf_ge _
      t_pos := htp'
      t_le := ht1
      t_zero := ht0'
      cut_error := hcut
      bounds := fun m => hz_bounds (le_max_left _ _) (le_max_right _ _)
      endpoint := by
        have h1 : Tendsto (fun m => 8 * t m ^ (5000 : ℕ)) atTop (𝓝 0) := by
          simpa using (ht0'.pow 5000).const_mul 8
        filter_upwards [h1.eventually_le_const hcr] with m hm
        exact hz_endpoint (hpr m) (hM m) hm
      certified := fun n hn => by
        have h1 : ∀ᶠ m in atTop, (4 * (n : ℝ) + 5) * t m ≤ 1 := by
          have h2 : Tendsto (fun m => (4 * (n : ℝ) + 5) * t m) atTop (𝓝 0) := by
            simpa using ht0'.const_mul (4 * (n : ℝ) + 5)
          exact h2.eventually_le_const one_pos
        filter_upwards [h1] with m hm
        refine hz_certified (hpr m) (hM m) hn ?_
        have h3 : t m ^ (-20 : ℝ) ≤ ((zs m).H.L : ℝ) := (zs m).H.hL_ge_tm20
        have h4 : t m ^ (-1 : ℝ) ≤ t m ^ (-20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (htp' m) (ht1 m) (by norm_num)
        have h5 : 4 * (n : ℝ) + 5 ≤ t m ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ (htp' m)]; exact hm
        have h6 : ((4 * n + 4 : ℕ) : ℝ) < ((zs m).H.L : ℝ) := by push_cast; linarith
        exact_mod_cast h6
      margV := fun m n hn i => (hM m).margV n hn i
      probY := fun n hn => by
        filter_upwards [hlog.eventually_ge_atTop (n : ℝ)] with m hm i
        exact (hM m).probY n hn hm i
      frozen := fun l hl => by
        filter_upwards [hmt.eventually_gt_atTop (J l)] with m hm
        exact hz_frozen (hpr m) (hM m) hm (fun i h1 _ => (hJ l hl (zs m)).1 i h1) (hJ l hl (zs m)).2 (Nat.le_ceil _)
      unif_int := fun δ hδ => by
        have h1 : Tendsto (fun n : ℕ => 3584 * Real.pi * (D * Real.exp (-c_D * (n : ℝ) ^ ζ'))) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n : ℕ => c_D * (n : ℝ) ^ ζ') atTop atTop :=
            ((tendsto_rpow_atTop hζ').comp tendsto_natCast_atTop_atTop).const_mul_atTop hcD
          have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul D).const_mul (3584 * Real.pi)
          simpa [Function.comp_def, neg_mul] using h3
        obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_le_const (half_pos hδ)).and (eventually_ge_atTop n₀)).exists
        have h4 : Tendsto (fun m => 3584 * Real.pi * (D * t m ^ θ') +
            147456 * Real.pi * 27 * K ^ n * t m ^ (7 / 10 : ℝ)) atTop (𝓝 0) := by
          have h5 := (((hpow θ' hθ').const_mul D).const_mul (3584 * Real.pi)).add
            ((hpow (7 / 10) (by norm_num)).const_mul (147456 * Real.pi * 27 * K ^ n))
          simpa using h5
        refine ⟨K ^ n, ?_⟩
        filter_upwards [h4.eventually_le_const (half_pos hδ),
          hlog.eventually_ge_atTop ((n : ℝ) / c₁)] with m hm1 hm2 i
        refine signE_tail _ σ (htp' m) hδ.le i ((htail m n hn2 ?_ i).trans (ENNReal.ofReal_le_ofReal ?_))
        · exact ((div_le_iff₀ hc₁).mp hm2).trans_eq (mul_comm _ _)
        · have h6 : t m ^ (-(3 / 10 : ℝ)) * t m = t m ^ (7 / 10 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one (t m)]
            rw [← Real.rpow_add (htp' m)]; norm_num
          calc 3584 * Real.pi * (D * (Real.exp (-c_D * (n : ℝ) ^ ζ') + t m ^ θ')) +
                147456 * Real.pi * (27 * t m ^ (-(3 / 10 : ℝ))) * t m * K ^ n
              = 3584 * Real.pi * (D * Real.exp (-c_D * (n : ℝ) ^ ζ')) + (3584 * Real.pi * (D * t m ^ θ') +
                147456 * Real.pi * 27 * K ^ n * (t m ^ (-(3 / 10 : ℝ)) * t m)) := by ring
            _ ≤ δ := by rw [h6]; linarith }
  exact ⟨F, zs, co, cc, J, ⟨rfl, rfl, HEq.rfl⟩, fun _ => rfl,
    fun m => (hc0 m).trans ((min_le_right _ _).trans (min_le_right _ _)), hpr, fun m => (zs m).H.hL_ge_tm20, hLle, hmt, ht0'⟩

/-- The same without the list of properties of the horizons. -/
theorem Rows.exists_runSeq (R : Rows k) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ (F : RunSeq σ (bandU a b) (bandV a b)) (zs : ℕ → Hz k)
      (co cc : ℝ) (J : ℕ → ℕ), (∀ m, (zs m).σ = σ) ∧ F.L = (fun m => (zs m).H.L) ∧
        F.t = (fun m => (zs m).H.clock (zs m).H.m) ∧ HEq F.run (fun m => R.hz co cc J (zs m)) ∧
        (∀ m, PrecSmall (zs m).P (zs m).H) := by
  obtain ⟨σ₀, h0, h⟩ := R.exists_runSeq_horizons one_pos Factor.one
  refine ⟨σ₀, h0, fun σ h1 h2 => ?_⟩
  obtain ⟨F, zs, co, cc, J, ⟨e1, e2, e3⟩, e4, -, e5, -⟩ := h σ h1 h2
  exact ⟨F, zs, co, cc, J, e4, e1, e2, e3, e5⟩

/-- **The interface is satisfied on every compact part of the band**, for small `σ`. -/
theorem exists_runSeq (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → Nonempty (RunSeq σ (bandU a b) (bandV a b)) := by
  obtain ⟨c, ⟨R⟩⟩ := exists_rows ha hab hb
  obtain ⟨σ₀, h0, h⟩ := R.exists_runSeq
  exact ⟨σ₀, h0, fun σ h1 h2 => let ⟨F, _⟩ := h σ h1 h2; ⟨F⟩⟩

end

end Anderson3D.Dens
