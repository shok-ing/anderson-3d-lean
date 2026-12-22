import Anderson3D.DensInst

/-!
# The finished run as an instance of the interface, with named cutoffs

`Rows.exists_runSeq_fam` : `Rows.exists_runSeq_horizons` with `co := R.fam.c_ord_cut`, `cc := R.fam.c_clr_cut` and with
the clause `MaskBounds` for these cutoffs at every horizon. The proof is the one of `DensInst`, which hides both.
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

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- **The finished run is an instance of the interface**, with the cutoffs of the family named and with the mask bounds
of each horizon for these cutoffs, the constants being the same for all horizons. -/
theorem Rows.exists_runSeq_fam (R : Rows k) {t₁ : ℝ} (ht₁ : 0 < t₁) (kf : Factor) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ (F : RunSeq σ (bandU a b) (bandV a b)) (zs : ℕ → Hz k)
      (J : ℕ → ℕ), (F.L = (fun m => (zs m).H.L) ∧
        F.t = (fun m => (zs m).H.clock (zs m).H.m) ∧ HEq F.run (fun m => R.hz R.fam.c_ord_cut R.fam.c_clr_cut J (zs m))) ∧
      (∃ C_V C_Y c_Y ζ θ : ℝ, ∀ m, MaskBounds (R.inp (zs m)) (R.geo (zs m)) R.fam.c_ord_cut R.fam.c_clr_cut
        C_V C_Y c_Y ζ θ) ∧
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
  exact ⟨F, zs, J, ⟨rfl, rfl, HEq.rfl⟩, ⟨C_V, C_Y, c_Y, ζ, θ, hM⟩, fun _ => rfl,
    fun m => (hc0 m).trans ((min_le_right _ _).trans (min_le_right _ _)), hpr, fun m => (zs m).H.hL_ge_tm20, hLle, hmt, ht0'⟩

end

end Anderson3D.Dens
