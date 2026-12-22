import Anderson3D.GapBIn3

/-!
# Part B inputs, section 4: the normalized local heat context

`IsLocalCtx` describes the heat context of the component of `y` in terms of the records near `y`, the
prescribed core values and the energy cell. All data of the context are zero where the process does
not use them (diagonal, reports and stored variables off the cut box; core values off the component).

* `box_of_records`: for the records of a legal state, the box so described is the clearing box of the
  state itself (`BoxOfState`), and the component is an eligible component of the state;
* `exists_localCtx`: the context exists.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open AndersonTools
open AndersonTools.Freedman

noncomputable section

/-- Record of a site: what the clearing step reads of it. -/
structure SiteRec where
  kind : SiteKind
  a : ℝ
  r : ℂ
  pending : Bool

/-- Records of a state on `W`, with an inert default outside. -/
def recOf {L : ℕ} [NeZero L] (W : Finset (Torus3D L)) (st : GlobalStageState L) :
    Torus3D L → SiteRec := fun x =>
  if x ∈ W then ⟨(st.site x).kind, (st.site x).a, (st.site x).rStored, (st.site x).pending⟩
  else ⟨.auxiliary, 0, 0, false⟩

lemma recOf_congr {L : ℕ} [NeZero L] {W : Finset (Torus3D L)} {st st' : GlobalStageState L}
    (h : RecAgree W st st') : recOf W st = recOf W st' := by
  funext x
  by_cases hx : x ∈ W
  · obtain ⟨h1, h2, h3, h4⟩ := h x hx
    simp only [recOf, hx, ↓reduceIte, h1, h2, h3, h4]
  · simp only [recOf, hx, ↓reduceIte]

section Rec

variable {L : ℕ} [NeZero L]

def recTerm (R : Torus3D L → SiteRec) : Finset (Torus3D L) :=
  Finset.univ.filter fun x => (R x).kind = .terminal

def recPend (R : Torus3D L → SiteRec) : Finset (Torus3D L) :=
  Finset.univ.filter fun x => (R x).kind ≠ .terminal ∧ (R x).pending = true

/-- Pending component of `y` read off the records. -/
def recCore (R : Torus3D L → SiteRec) (t : ℝ) (y : Torus3D L) : Finset (Torus3D L) :=
  pendComp (recPend R) (clearingRConn t) y

/-- Clearing cut box of `y` read off the records. -/
def recBox (R : Torus3D L → SiteRec) (t : ℝ) (y : Torus3D L) : Finset (Torus3D L) :=
  clearingCutBox L (recTerm R) (recCore R t y) (clearingRInner t)

/-- Stored diagonal entry of a record. -/
def recDiag (r : SiteRec) (t : ℝ) : ℂ :=
  match r.kind with
  | .terminal => (r.a : ℂ)
  | _ => (r.a : ℂ) - (t : ℂ) * r.r

lemma recPend_recOf (W : Finset (Torus3D L)) (st : GlobalStageState L) :
    recPend (recOf W st) = st.pendingSet ∩ W := by
  ext x
  unfold recPend GlobalStageState.pendingSet
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
  by_cases hx : x ∈ W <;> simp [recOf, hx]

lemma recTerm_recOf (W : Finset (Torus3D L)) (st : GlobalStageState L) :
    recTerm (recOf W st) = st.terminalSet ∩ W := by
  ext x
  unfold recTerm GlobalStageState.terminalSet
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
  by_cases hx : x ∈ W <;> simp [recOf, hx]

end Rec

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The box input of the component of `y`, from the records `R`. -/
structure IsLocalInp (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (B0 : ℕ) (y : Torus3D H.L)
    (R : Torus3D H.L → SiteRec) (inp : HeatBoxInput H.L) : Prop where
  t_eq : inp.t = H.clock (s + 1)
  tf_eq : inp.t_f = H.clock H.m
  lam_eq : inp.lam = H.lam
  A_eq : inp.A_bound = heatEntryABound P
  B0_eq : inp.B0 = B0
  B_eq : inp.B = recCore R (H.clock (s + 1)) y
  Q_eq : inp.Q = recBox R (H.clock (s + 1)) y
  A0_eq : inp.A0 = inp.Q.filter fun x => (R x).kind ≠ .terminal
  y0_eq : inp.y0 = fun x => if x ∈ inp.Q then recDiag (R x) (H.clock (s + 1)) else 0
  b_eq : inp.b_ext = fun x => if x ∈ inp.Q then (R x).a else 0
  r_eq : inp.r_ext = fun x => if x ∈ inp.Q then (R x).r else 0
  κ_eq : inp.κ = H.κ

/-- **The local heat context** at `y`: records `R`, core values `c`, energy cell `(lo, hi)`. -/
structure IsLocalCtx (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (B0 : ℕ) (y : Torus3D H.L)
    (R : Torus3D H.L → SiteRec) (c : Torus3D H.L → ℝ) (lo hi : ℝ) (ctx : HeatExecCtx H.L) : Prop where
  pend : y ∈ recPend R
  small : ((recCore R (H.clock (s + 1)) y).card : ℝ) ≤ H.clock (s + 1) ^ (-Freedman.nuPar)
  inp : IsLocalInp P H s B0 y R ctx.D.inp
  consts : (heatConstsOf P B0).Matches ctx.D
  lo_eq : ctx.D.E_lo = lo
  hi_eq : ctx.D.E_hi = hi
  core : ctx.D.y_core_fin = c

section Box

variable {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (hleg : LegalStageBoundary P H η st)
  {s : Fin H.m} (hstage : st.stage = s.val + 1) (hok : HeatEntryClockOK P (H.clock (s.val + 1)))
  {y : Torus3D H.L}

include hleg hstage hok

/-- The component of `y` read off the records in the ball is its component in the state, provided one
of the two is small. -/
lemma recCore_eq (hy : y ∈ st.pendingSet)
    (hsm : ((recCore (recOf (recBall H s y) st) (H.clock (s.val + 1)) y).card : ℝ) ≤
      H.clock (s.val + 1) ^ (-Freedman.nuPar)) :
    recCore (recOf (recBall H s y) st) (H.clock (s.val + 1)) y =
        pendComp st.pendingSet (clearingRConn st.t) y ∧
      recBox (recOf (recBall H s y) st) (H.clock (s.val + 1)) y =
        clearingCutBox H.L st.terminalSet (pendComp st.pendingSet (clearingRConn st.t) y)
          (clearingRInner st.t) ∧
      recBox (recOf (recBall H s y) st) (H.clock (s.val + 1)) y ⊆ recBall H s y := by
  have ht : st.t = H.clock (s.val + 1) := by rw [hleg.t_eq, hstage]
  set t := H.clock (s.val + 1) with htdef
  have ht0 : 0 < t := H.clock_pos _
  set W := recBall H s y
  set R := recOf W st
  have h8 := hok.2.2.2.2.2.2.2.1
  have hconn : (clearingRConn t : ℝ) ≤ t ^ (-8 : ℝ) := Nat.floor_le (Real.rpow_nonneg ht0.le _)
  have hcR : ((recCore R t y).card : ℝ) * (clearingRConn t : ℝ) ≤ t ^ (-Freedman.nuPar) * t ^ (-8 : ℝ) :=
    mul_le_mul hsm hconn (Nat.cast_nonneg _) (Real.rpow_nonneg ht0.le _)
  have hpad0 : (0 : ℝ) ≤ (clearingRPad P t : ℝ) := Nat.cast_nonneg _
  have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg ht0.le _⟩
  have hyR : y ∈ st.pendingSet ∩ W := Finset.mem_inter.mpr ⟨hy, hyW⟩
  have hPR : recPend R = st.pendingSet ∩ W := recPend_recOf W st
  have hdist : ∀ z ∈ recCore R t y, (torusL1Dist H.L y z : ℝ) + (clearingRConn t : ℝ) ≤
      t ^ (-Freedman.nuPar) * t ^ (-8 : ℝ) := fun z hz => by
    have h := pendComp_dist_le (S := recPend R) (hPR ▸ hyR) hz
    refine le_trans ?_ hcR
    exact_mod_cast h
  have hcore : recCore R t y = pendComp st.pendingSet (clearingRConn t) y := by
    have h := pendComp_inter (R := clearingRConn t) hyR fun z hz w _ hzw => by
      have h1 := hdist z (by unfold recCore; rw [hPR]; exact hz)
      have h2 : (torusL1Dist H.L y w : ℝ) ≤ torusL1Dist H.L y z + torusL1Dist H.L z w := by
        exact_mod_cast torusL1Dist_triangle H.L y z w
      have h3 : (torusL1Dist H.L z w : ℝ) ≤ clearingRConn t := by exact_mod_cast hzw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    unfold recCore; rw [hPR]; exact h
  have hQW : clearingCutBox H.L st.terminalSet (pendComp st.pendingSet (clearingRConn t) y)
      (clearingRInner t) ⊆ W := fun x hx => by
    obtain ⟨b, hb, hxb⟩ := clearingCutBox_pad_radius st.terminalSet _ (clearingRInner t)
      (fun u v => ht ▸ hleg.collapsed_metric u v) x hx
    have h1 := hdist b (hcore ▸ hb)
    have h2 : (torusL1Dist H.L y x : ℝ) ≤ torusL1Dist H.L y b + torusL1Dist H.L x b := by
      rw [torusL1Dist_comm H.L x b]; exact_mod_cast torusL1Dist_triangle H.L y b x
    have h3 : (torusL1Dist H.L x b : ℝ) ≤ clearingRPad P t := by exact_mod_cast hxb
    have h4 : (0 : ℝ) ≤ (clearingRConn t : ℝ) := Nat.cast_nonneg _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hbox : recBox R t y = clearingCutBox H.L st.terminalSet
      (pendComp st.pendingSet (clearingRConn t) y) (clearingRInner t) := by
    unfold recBox; rw [hcore, recTerm_recOf]
    exact clearingCutBox_inter hL3 hQW
  rw [ht]
  exact ⟨hcore, hbox, hbox ▸ hQW⟩

/-- **The local box is the real one.** -/
theorem box_of_records {B0 : ℕ} {inp : HeatBoxInput H.L}
    (hy : y ∈ recPend (recOf (recBall H s y) st))
    (hsm : ((recCore (recOf (recBall H s y) st) (H.clock (s.val + 1)) y).card : ℝ) ≤
      H.clock (s.val + 1) ^ (-Freedman.nuPar))
    (hinp : IsLocalInp P H s.val B0 y (recOf (recBall H s y) st) inp) :
    pendComp st.pendingSet (clearingRConn st.t) y ∈ eligibleSmallComponents st (clearingRConn st.t) ∧
      BoxOfState P H st (pendComp st.pendingSet (clearingRConn st.t) y) inp ∧
      inp.Q ⊆ recBall H s y := by
  have ht : st.t = H.clock (s.val + 1) := by rw [hleg.t_eq, hstage]
  have hyP : y ∈ st.pendingSet := (Finset.mem_inter.mp (recPend_recOf (recBall H s y) st ▸ hy)).1
  obtain ⟨h1, h2, h3⟩ := recCore_eq hleg hstage hok hyP hsm
  have hQW : inp.Q ⊆ recBall H s y := hinp.Q_eq ▸ h3
  have hrec : ∀ x ∈ inp.Q, recOf (recBall H s y) st x =
      ⟨(st.site x).kind, (st.site x).a, (st.site x).rStored, (st.site x).pending⟩ := fun x hx => by
    simp only [recOf, hQW hx, ↓reduceIte]
  refine ⟨Finset.mem_filter.mpr ⟨pendComp_mem_components hyP, ?_⟩, ?_, hQW⟩
  · rw [← h1, ht]; exact hsm
  · exact
      { Q_eq := hinp.Q_eq.trans h2
        A0_eq := by
          rw [hinp.A0_eq]; ext x
          by_cases hx : x ∈ inp.Q
          · simp [hx, hrec x hx, GlobalStageState.activeSet]
          · simp [hx]
        B_eq := hinp.B_eq.trans h1
        t_eq := hinp.t_eq.trans ht.symm
        lam_eq := hinp.lam_eq
        A_eq := hinp.A_eq
        y0_eq := fun x hx => by
          rw [hinp.y0_eq]; simp only [hx, ↓reduceIte, hrec x hx, recDiag, ← ht]; rfl
        b_eq := fun x hx => by rw [hinp.b_eq]; simp only [hx, ↓reduceIte, hrec x hx]
        r_eq := fun x hx => by rw [hinp.r_eq]; simp only [hx, ↓reduceIte, hrec x hx] }

/-- The local box input of an eligible component exists. -/
theorem exists_localInp (hclear : s.val + 1 ≤ H.J_clear) (B0 : ℕ)
    (hy : y ∈ recPend (recOf (recBall H s y) st))
    (hsm : ((recCore (recOf (recBall H s y) st) (H.clock (s.val + 1)) y).card : ℝ) ≤
      H.clock (s.val + 1) ^ (-Freedman.nuPar)) :
    ∃ inp : HeatBoxInput H.L, IsLocalInp P H s.val B0 y (recOf (recBall H s y) st) inp := by
  have ht : st.t = H.clock (s.val + 1) := by rw [hleg.t_eq, hstage]
  have hyP : y ∈ st.pendingSet := (Finset.mem_inter.mp (recPend_recOf (recBall H s y) st ▸ hy)).1
  obtain ⟨h1, h2, h3⟩ := recCore_eq hleg hstage hok hyP hsm
  set R := recOf (recBall H s y) st
  set B := pendComp st.pendingSet (clearingRConn st.t) y with hBdef
  have hB : B ∈ eligibleSmallComponents st (clearingRConn st.t) :=
    Finset.mem_filter.mpr ⟨pendComp_mem_components hyP, by rw [← h1, ht]; exact hsm⟩
  have hokt : HeatEntryClockOK P st.t := ht ▸ hok
  have ht0 : 0 < st.t := ht ▸ H.clock_pos _
  let inp0 := mkHeatBoxInput P H η st hleg (hstage ▸ hclear) (heatEntryABound P)
    (one_le_heatEntryABound P) B0 (clearingRConn st.t) (clearingRInner st.t) (clearingRPad P st.t) B hB
    (clearingCutBox_pad_radius st.terminalSet B (clearingRInner st.t) fun u v => hleg.collapsed_metric u v)
    (by
      refine le_trans ?_ hokt.2.2.2.2.2.2.1
      push_cast
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hB).2 (by positivity))
  have hQ : inp0.Q = recBox R (H.clock (s.val + 1)) y := h2.symm
  refine ⟨{ inp0 with
      y0 := fun x => if x ∈ inp0.Q then recDiag (R x) (H.clock (s.val + 1)) else 0
      b_ext := fun x => if x ∈ inp0.Q then (R x).a else 0
      r_ext := fun x => if x ∈ inp0.Q then (R x).r else 0 }, ?_⟩
  exact
    { t_eq := ht
      tf_eq := rfl
      lam_eq := rfl
      A_eq := rfl
      B0_eq := rfl
      B_eq := h1.symm
      Q_eq := hQ
      A0_eq := by
        change inp0.Q ∩ st.activeSet = inp0.Q.filter fun x => (R x).kind ≠ .terminal
        ext x
        by_cases hx : x ∈ inp0.Q
        · have hxW : x ∈ recBall H s y := h3 (hQ ▸ hx)
          simp [hx, R, recOf, hxW, GlobalStageState.activeSet]
        · simp [hx]
      y0_eq := rfl
      b_eq := rfl
      r_eq := rfl
      κ_eq := rfl }

end Box

/-- **Existence of the local heat context** on a cell `(lo, hi)`, from legal states off a finite set of
energies which all have the records `R` near `y`. -/
theorem exists_localCtx {η : Torus3D H.L → Bool} (st : ℝ → GlobalStageState H.L) {s : Fin H.m}
    (hclear : s.val + 1 ≤ H.J_clear) (hok : HeatEntryClockOK P (H.clock (s.val + 1))) (B0 : ℕ)
    (hlam : H.lam ≤ (heatConstsOf P B0).lamStar) (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar)
    {y : Torus3D H.L} {R : Torus3D H.L → SiteRec} {c : Torus3D H.L → ℝ} {lo hi : ℝ} (F : Finset ℝ)
    (hlt : lo < hi) (hlo : P.u ≤ lo) (hhi : hi ≤ P.v)
    (hleg : ∀ E ∈ Ioo lo hi, E ∉ F → (st E).stage = s.val + 1 ∧ LegalStageBoundary P H η (st E))
    (hE : ∀ E ∈ Ioo lo hi, E ∉ F → (st E).E = E)
    (hcoup : ∀ E ∈ Ioo lo hi, E ∉ F → ∀ x ∈ (st E).activeSet, x ∉ (st E).pendingSet →
      ((st E).site x).kind = .coupled)
    (hR : ∀ E ∈ Ioo lo hi, E ∉ F → recOf (recBall H s y) (st E) = R)
    (hy : y ∈ recPend R)
    (hsm : ((recCore R (H.clock (s.val + 1)) y).card : ℝ) ≤ H.clock (s.val + 1) ^ (-Freedman.nuPar))
    (hc : ∀ b ∈ recCore R (H.clock (s.val + 1)) y, |c b| ≤ P.σ) :
    ∃ ctx : HeatExecCtx H.L, IsLocalCtx P H s.val B0 y R c lo hi ctx := by
  obtain ⟨E₀, hE₀, hF₀⟩ := (Ioo_infinite hlt).exists_notMem_finset F
  obtain ⟨hst₀, hleg₀⟩ := hleg E₀ hE₀ hF₀
  obtain ⟨inp, hinp⟩ : ∃ inp, IsLocalInp P H s.val B0 y R inp := by
    have h := exists_localInp hleg₀ hst₀ hok (y := y) hclear B0 (by rw [hR E₀ hE₀ hF₀]; exact hy)
      (by rw [hR E₀ hE₀ hF₀]; exact hsm)
    rwa [hR E₀ hE₀ hF₀] at h
  have hbox := fun E (h1 : E ∈ Ioo lo hi) (h2 : E ∉ F) =>
    box_of_records (hleg E h1 h2).2 (hleg E h1 h2).1 hok (y := y) (B0 := B0) (inp := inp)
      (by rw [hR E h1 h2]; exact hy) (by rw [hR E h1 h2]; exact hsm) (by rw [hR E h1 h2]; exact hinp)
  have hokE := fun E (h1 : E ∈ Ioo lo hi) (h2 : E ∉ F) => show HeatEntryClockOK P (st E).t by
    rw [(hleg E h1 h2).2.t_eq, (hleg E h1 h2).1]; exact hok
  have hs : EntryStatic P inp := entryStatic_of_state hleg₀ hclear hst₀ (hbox E₀ hE₀ hF₀).1
    (hokE E₀ hE₀ hF₀) (hcoup E₀ hE₀ hF₀) (hbox E₀ hE₀ hF₀).2.1
  have hG : ∀ E ∈ Ioo lo hi, E ∉ F → EntryG0 inp E := fun E h1 h2 => by
    have h := entryG0_of_state (hleg E h1 h2).2 hclear (hleg E h1 h2).1 (hbox E h1 h2).1
      (hokE E h1 h2) (hcoup E h1 h2) (hbox E h1 h2).2.1
    rwa [hE E h1 h2] at h
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hlam0 : 0 < inp.lam := by
    have h1 := inp.ht_pos.trans_le inp.ht_le_lam
    have h2 : 0 ≤ inp.lam := by rw [hinp.lam_eq]; exact Real.sqrt_nonneg _
    exact lt_of_le_of_ne h2 fun h => by rw [← h] at h1; simp at h1
  let D := mkEntryOfFacts inp hs hL3 hlam0 hlt hlo hhi c (fun b hb => hc b (hinp.B_eq ▸ hb)) F hG
  have hK : (heatConstsOf P B0).Matches D := ⟨rfl, rfl, rfl, hinp.A_eq, hinp.B0_eq⟩
  let ctx := mkHeatExecCtx (heatConstsOf P B0) D hK (by change inp.lam ≤ _; rw [hinp.lam_eq]; exact hlam)
    (by
      change inp.t ≤ _
      rw [hinp.t_eq]; exact (HeatTrialInputs.clock_succ_le_clock0 (H := H) s.val).trans hsmall)
    (by change inp.t_f < inp.lam ^ 2; rw [hinp.tf_eq, hinp.lam_eq]; exact horizon_tf_lt_lam_sq P H)
  have hD : ctx.D = D := mkHeatExecCtx_D _ _ _ _ _ _
  refine ⟨ctx, hy, hsm, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hD]
  · exact hinp
  · exact hK
  all_goals rfl

end

end Anderson3D.GapBIn
