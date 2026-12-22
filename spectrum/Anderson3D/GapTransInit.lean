import Anderson3D.GapTransLink
import Anderson3D.GapLocTile
import Anderson3D.GapAPreMain

/-!
# Transfer stored → exact, 15: entry data of the two initial states

`entD_init`, `entC_init`: the discrete part of `Ent` for `initTileExecStateM` and `locInit`, from
the coordinate facts `EntryCoord` of the exact state, equality of the stored records in the box, and
`‖rExact - rStored‖ ≤ δ` there.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)}

/-- Size of `X = t⁻¹` against the constants of `P`. -/
structure SizeC (T : TileConfig P H s l) (X η : ℝ) : Prop where
  two : 2 ≤ X
  Cr : P.C_r ≤ X
  cr : X⁻¹ ≤ P.c_r
  CA : P.C_A ≤ X
  cA : X⁻¹ ≤ P.c_A
  w : X⁻¹ ≤ P.w
  q : X⁻¹ ≤ P.q
  eta : 0 ≤ η
  lam : H.lam ≤ 1
  re : 2 * H.lam * P.C_r + T.t * P.C_r ^ 2 ≤ 1 / 2

/-- **The stored records are those of the exact state in the box**, and the active variables are close. -/
structure RecAgree (B : Finset (Torus3D H.L)) (δ : ℝ) (st : GlobalStageState H.L) (m m' : Torus3D H.L → ℝ)
    (σ σ' : Torus3D H.L → Bool) (rec : Torus3D H.L → SiteData) : Prop where
  site : ∀ i ∈ B, eraseExact (st.site i) = eraseExact (rec i)
  mass : ∀ i ∈ B, (st.site i).kind ≠ .terminal → m i = m' i
  sign : ∀ i ∈ B, σ i = σ' i
  near : ∀ i ∈ B, (st.site i).kind ≠ .terminal → ‖(st.site i).rExact - (st.site i).rStored‖ ≤ δ

/-- Preconversion moves the active variable by a function of the stored data. -/
lemma preconvert_diff {t : ℝ} (ht : t ≠ 0) {d d' : SiteData} (h : eraseExact d = eraseExact d') :
    (preconvertSite t d).rExact - (preconvertSite t d').rExact = d.rExact - d'.rExact := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := eraseExact_eq_iff.mp h
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold preconvertSite
  rw [h1]
  split_ifs
  · dsimp only
    rw [h2, h4]
    field_simp
    ring
  · rfl

section
variable {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
  {rec : Torus3D H.L → SiteData} {Er η C0 : ℝ}

lemma initE_site (i : Torus3D H.L) : (initTileExecStateM T st m σ : TileExecState P H T).curSt.site i = preSiteM T st m i := rfl

lemma initE_kind (i : Torus3D H.L) :
    (preSiteM T st m i).kind = .terminal ↔ (st.site i).kind = .terminal :=
  preSiteM_terminal T st m i

lemma initE_mass {i : Torus3D H.L} (hi : (preSiteM T st m i).kind ≠ .terminal) :
    (initTileExecStateM T st m σ : TileExecState P H T).portMass i = m i ∧ preMass st m i = m i := by
  have h : preMass st m i = m i := by
    unfold preMass
    refine ite_eq_left ?_
    simpa [GlobalStageState.activeSet] using fun h => hi ((initE_kind i).2 h)
  exact ⟨(initM_portMass T st m σ i).trans h, h⟩

lemma initE_sqrt (i : Torus3D H.L) : (initTileExecStateM T st m σ : TileExecState P H T).sqrtA i =
    cSqrt (sA ((preSiteM T st m i).kind = .coupled) (preSiteM T st m i).a (preSiteM T st m i).ℓ
      ((initTileExecStateM T st m σ : TileExecState P H T).portMass i * T.t) (preSiteM T st m i).rExact) := rfl

/-- Real part of `A` at a coupled site. -/
lemma reA_ge (hz : SizeC T X η) {a τ : ℝ} {r : ℂ} (ha : |a| ≤ H.lam) (hτ0 : 0 ≤ τ) (hτ : τ ≤ T.t) (hr : ‖r‖ ≤ P.C_r) :
    1 / 2 ≤ (Replay.A_coupled a τ r).re := by
  have hlam : 0 ≤ H.lam := (abs_nonneg _).trans ha
  have h1 : ‖2 * (a : ℂ) * r - (τ : ℂ) * r ^ 2‖ ≤ 1 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have h3 : 2 * ‖a‖ * ‖r‖ ≤ 2 * H.lam * P.C_r :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hr (norm_nonneg _) (by linarith)
    have h4 : τ * ‖r‖ ^ 2 ≤ T.t * P.C_r ^ 2 :=
      mul_le_mul hτ (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) T.t_pos.le
    linarith [hz.re]
  have h5 : Replay.A_coupled a τ r = 1 + (2 * (a : ℂ) * r - (τ : ℂ) * r ^ 2) := by
    unfold Replay.A_coupled; ring
  rw [h5, Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1]

/-- **Discrete entry data.** -/
theorem entD_init (hz : SizeC T X η) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1) (hG : GuardIn T B)
    (hA : RecAgree B δ st m m' σ σ' rec) (hc : EntryCoord T η C0 σ (preSiteM T st m) (preMass st m))
    (hslot : ∀ v ∈ T.slotList, (preSiteM T st m v).kind = .coupled → T.allAux = false ∧ (preSiteM T st m v).pending = false)
    (haux : ∀ i ∈ B, (preSiteM T st m i).kind = .auxiliary → |(preSiteM T st m i).a| ≤ X) :
    EntD T X δ B (initTileExecStateM T st m σ) (locInit T B Er rec m' σ') := by
  have hD := discEq_locInit hG Er hA.site hA.mass hA.sign
  have hX0 : 0 < X := by linarith [hz.two]
  have hη := hz.eta
  have hSite := fun i hi => eraseExact_eq_iff.mp (hD.site i hi)
  refine ⟨hz.two, hδ, hs, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    fun i hi => (hSite i hi).1.symm, fun i hi => (hSite i hi).2.1.symm, fun i hi => (hSite i hi).2.2.1.symm,
    fun i hi => (hSite i hi).2.2.2.2.1.symm, fun i hi => (hD.mass i hi).symm, fun i hi => (hD.sign i hi).symm,
    ?_, fun x hx => hG.cascade x (List.mem_toFinset.mpr hx), ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine (preconvertStateM_kind_terminal T.t _ _ _ i).2 ?_
    unfold locState; dsimp only; rw [ite_eq_right hi]; rfl
  · intro i hi hk
    have hk' : (preSiteM T st m i).kind ≠ .terminal := hk
    have h := hc.site i hk'
    obtain ⟨m1, m2⟩ := initE_mass (σ := σ) hk'
    rw [m2] at h
    have hst : (st.site i).kind ≠ .terminal := fun h' => hk' ((initE_kind i).2 h')
    have hell : (preSiteM T st m i).kind ≠ .coupled → P.c_A ≤ (preSiteM T st m i).ℓ ∧ (preSiteM T st m i).ℓ ≤ P.C_A := by
      intro hn
      have ha : (preSiteM T st m i).kind = .auxiliary := by
        cases h' : (preSiteM T st m i).kind
        · exact absurd h' hn
        · rfl
        · exact absurd h' hk'
      have h1 := h.A_lo
      have h2 := h.A_hi
      unfold siteAv at h1 h2
      rw [ite_eq_right hn, Complex.norm_real, Real.norm_of_nonneg (h.ell_nn ha)] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hm0 : 0 ≤ m i := P.hq0.le.trans h.mass_lo
    have hacoup : (preSiteM T st m i).kind = .coupled → |(preSiteM T st m i).a| ≤ H.lam := fun hcp => by
      rw [h.rep hcp]
      exact abs_reportVal_le H T.hs_lt (h.clock.elim (fun h => by rw [h]; exact T.hs_lt.le) fun h => by rw [h]; exact T.hs_lt) _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, initE_sqrt i, ?_⟩
    · exact h.r_hi.trans (by linarith [hz.Cr])
    · exact le_trans (by linarith [hz.cr]) h.r_lo
    · by_cases hcp : (preSiteM T st m i).kind = .coupled
      · exact (hacoup hcp).trans (by linarith [hz.lam, hz.two])
      · refine haux i hi ?_
        cases h' : (preSiteM T st m i).kind
        · exact absurd h' hcp
        · rfl
        · exact absurd h' hk'
    · exact fun hn => hz.cA.trans (hell hn).1
    · exact fun hn => (hell hn).2.trans hz.CA
    · rw [m1]; exact mul_nonneg hm0 T.t_pos.le
    · rw [m1]; exact (mul_le_mul h.mass_hi T.t_le_one T.t_pos.le zero_le_one).trans (by norm_num)
    · -- the active variables stay close
      have hP := preconvSet_congr hG (st := st) (st' := locState B s (H.clock s) (H.clock 0) Er rec) (fun j hj => by
        unfold locState; dsimp only; rw [ite_eq_left hj]; exact hA.site j hj)
      have e1 : (initTileExecStateM T st m σ : TileExecState P H T).curSt.site i =
          if i ∈ T.preconvSet st then preconvertSite (m i * T.t) (st.site i) else st.site i := rfl
      have hloc : (locState B s (H.clock s) (H.clock 0) Er rec).site i = { rec i with rExact := (rec i).rStored } := by
        unfold locState; dsimp only; rw [ite_eq_left hi]
      have e2 : (locInit T B Er rec m' σ').curSt.site i =
          if i ∈ T.preconvSet st then preconvertSite (m i * T.t) { rec i with rExact := (rec i).rStored }
          else { rec i with rExact := (rec i).rStored } := by
        change (if i ∈ T.preconvSet (locState B s (H.clock s) (H.clock 0) Er rec) then
          preconvertSite ((if i ∈ B then m' i else 0) * T.t) ((locState B s (H.clock s) (H.clock 0) Er rec).site i)
          else (locState B s (H.clock s) (H.clock 0) Er rec).site i) = _
        rw [← hP, hloc, ite_eq_left hi, hA.mass i hi hst]
      have hrs := (eraseExact_eq_iff.mp (hA.site i hi)).2.2.2.1
      have hnear : ‖(st.site i).rExact - (rec i).rStored‖ ≤ δ := by rw [← hrs]; exact hA.near i hi hst
      have hmt : m i * T.t ≠ 0 := (mul_pos (P.hq0.trans_le h.mass_lo) T.t_pos).ne'
      rw [e1, e2]
      split_ifs
      · rw [preconvert_diff hmt (d' := { rec i with rExact := (rec i).rStored }) (hA.site i hi)]; exact hnear
      · exact hnear
    · intro hcp
      have hcp' : (preSiteM T st m i).kind = .coupled := hcp
      unfold sA
      rw [ite_eq_left hcp, m1]
      refine reA_ge hz (hacoup hcp') (mul_nonneg hm0 T.t_pos.le) (mul_le_of_le_one_left T.t_pos.le h.mass_hi) ?_
      exact h.r_hi.trans (by linarith)
    · change cSqrt (sA (((locInit T B Er rec m' σ').curSt.site i).kind = .coupled) ((locInit T B Er rec m' σ').curSt.site i).a
        ((locInit T B Er rec m' σ').curSt.site i).ℓ ((locInit T B Er rec m' σ').portMass i * T.t)
        ((locInit T B Er rec m' σ').curSt.site i).rExact) = _
      have h1 := hSite i hi
      simp only [← h1.1, ← h1.2.1, ← h1.2.2.1, ← hD.mass i hi]
  · intro x hx hk
    obtain ⟨m1, m2⟩ := initE_mass (σ := σ) (i := x) hk
    rw [m1, ← m2]; exact (hc.slot x hx hk).1
  · intro x hx hk
    have hk' : (preSiteM T st m x).kind ≠ .terminal := fun h => by
      have : (preSiteM T st m x).kind = .coupled := hk
      rw [h] at this; exact SiteKind.noConfusion this
    have := (hc.site x hk').cons hk
    rw [(hc.slot x hx hk').1, one_mul] at this
    exact this
  · intro x hx hk f _
    have hk' : (preSiteM T st m x).kind ≠ .terminal := fun h => by
      have : (preSiteM T st m x).kind = .coupled := hk
      rw [h] at this; exact SiteKind.noConfusion this
    have h := hc.site x hk'
    have h1 : |dlt (preSiteM T st m x) P H s (σ x) f| ≤ 2 * H.lam :=
      abs_coupled_delta_le T.hs_lt (h.rep hk) (hc.slot x hx hk').2 (σ x) f
    have h2 : ‖(preSiteM T st m x).rExact‖ ≤ P.C_r := h.r_hi.trans (by linarith)
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by linarith [lam_nonneg H])
    have h4 : 0 ≤ T.t * P.C_r ^ 2 := mul_nonneg T.t_pos.le (sq_nonneg _)
    exact h3.trans (by linarith [hz.re])
  · intro ha x hx hk
    have := (hslot x hx hk).1
    rw [ha] at this; exact Bool.noConfusion this

/-- Masses and coordinate bounds at entry. -/
theorem entC_init (hz : SizeC T X η) (hc : EntryCoord T η C0 σ (preSiteM T st m) (preMass st m)) :
    EntC T X B (initTileExecStateM T st m σ) := by
  have hX := hz.two
  have hη := hz.eta
  have p1 : ∀ n : ℕ, 1 ≤ n → X ≤ X ^ n := fun n hn => by
    have := pow_le_pow_X hX hn; rwa [pow_one] at this
  have key : ∀ i ∈ (initTileExecStateM T st m σ : TileExecState P H T).curSt.activeSet,
      SiteOK P H s (P.c_r + η) (P.C_r - η) (P.c_A + η) (P.C_A - η) C0 (σ i) (preSiteM T st m i) (m i) ∧
      (initTileExecStateM T st m σ : TileExecState P H T).portMass i = m i := fun i hi => by
    have hk : (preSiteM T st m i).kind ≠ .terminal := mem_act.1 hi
    obtain ⟨m1, m2⟩ := initE_mass (σ := σ) hk
    have h := hc.site i hk
    rw [m2] at h
    exact ⟨h, m1⟩
  have hAv : ∀ i ∈ (initTileExecStateM T st m σ : TileExecState P H T).curSt.activeSet,
      tileSiteA T (initTileExecStateM T st m σ) i = siteAv (H.clock s) (preSiteM T st m i) (m i) := fun i hi => by
    unfold tileSiteA siteAv; rw [(key i hi).2]; rfl
  have hAn : ∀ i ∈ (initTileExecStateM T st m σ : TileExecState P H T).curSt.activeSet,
      0 < ‖tileSiteA T (initTileExecStateM T st m σ) i‖ ∧ ‖tileSiteA T (initTileExecStateM T st m σ) i‖ ≤ X := fun i hi => by
    rw [hAv i hi]
    exact ⟨lt_of_lt_of_le (by linarith [P.hcA_pos]) (key i hi).1.A_lo, (key i hi).1.A_hi.trans (by linarith [hz.CA])⟩
  refine ⟨hz.w, fun i hi => ?_, fun i hi => ?_, fun i hi _ => ?_, fun i hi _ => ?_, fun i hi _ => ?_, fun i hi _ hn => ?_⟩
  · rw [(key i hi).2]; exact hz.q.trans (key i hi).1.mass_lo
  · rw [(key i hi).2]; exact (key i hi).1.mass_hi
  · obtain ⟨a1, a2⟩ := hAn i hi
    have hq : (initTileExecStateM T st m σ : TileExecState P H T).sqrtA i * (initTileExecStateM T st m σ).sqrtA i =
        tileSiteA T (initTileExecStateM T st m σ) i := cSqrt_mul_self (norm_pos_iff.mp a1)
    have h1 : ‖(initTileExecStateM T st m σ : TileExecState P H T).sqrtA i‖ *
        ‖(initTileExecStateM T st m σ : TileExecState P H T).sqrtA i‖ ≤ X := by rw [← norm_mul, hq]; exact a2
    refine le_trans ?_ (p1 22 (by norm_num))
    nlinarith [norm_nonneg ((initTileExecStateM T st m σ : TileExecState P H T).sqrtA i)]
  · exact ((key i hi).1.r_hi.trans (by linarith [hz.Cr])).trans (p1 14 (by norm_num))
  · exact (hAn i hi).2.trans (p1 35 (by norm_num))
  · have h := (key i hi).1
    have ha : (preSiteM T st m i).kind = .auxiliary := by
      cases h' : (preSiteM T st m i).kind
      · exact absurd h' hn
      · rfl
      · exact absurd h' (mem_act.1 hi)
    have h1 := h.A_lo
    unfold siteAv at h1
    rw [ite_eq_right (by rw [ha]; exact fun h => SiteKind.noConfusion h), Complex.norm_real,
      Real.norm_of_nonneg (h.ell_nn ha)] at h1
    change X⁻¹ ≤ (preSiteM T st m i).ℓ
    linarith [hz.cA]

lemma recZero_init : RecZero (initTileExecStateM T st m σ : TileExecState P H T) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma recZero_loc : RecZero (locInit T B Er rec m' σ') :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end

end

end Anderson3D.GapTrans
