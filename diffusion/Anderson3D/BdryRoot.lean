import Anderson3D.DensRun
import Anderson3D.BdrySweepRun

/-!
# Boundary values, step (11), part 9: the first reset is small at EVERY energy

`Dens.rootAt_cell` gives the bound of the displacement of the first reset at SOME energy of the cell of
`E`. The records after the sweep are explicit functions of the entering records with coefficients which
are constant on the cell, and the exact records before the sweep and after the reset vary on the cell by
the stored precision only. So the bound holds at `E`, up to `precBd`.

* `swSite_rExact` : the record after the sweep is Lipschitz in the entering record, constant `4`.
* `sweep_rExact_cell` : two energies of one cell.
* `root_small` : `‖execZM (Ex3 z T) ω s st_in E i‖ ≤ budget3 + precBd` at every energy off the cuts and
  every active site.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The record of a site after the sweep, as a function of the entering record. -/
theorem swSite_rExact {s : ℕ} {e₁ e₂ sd₁ sd₂ : SiteData} {b b' h : Bool} {g₁ g₂ t₁ t₂ : Prop}
    {m₁ m₂ : ℝ} (h1 : SwSite P H s e₁ b b' h g₁ t₁ sd₁ m₁) (h2 : SwSite P H s e₂ b b' h g₂ t₂ sd₂ m₂)
    (ht1 : ¬t₁) (ht2 : ¬t₂) (hk : sd₁.kind = sd₂.kind) (hn : sd₁.kind ≠ .terminal)
    (hke : e₁.kind = e₂.kind) (ha : e₁.a = e₂.a) (hS : e₁.rStored = e₂.rStored) {lam C : ℝ}
    (hr1 : ‖e₁.rExact‖ ≤ C) (hr2 : ‖e₂.rExact‖ ≤ C)
    (hae : e₁.kind = .coupled → |e₁.a| ≤ lam) (has : sd₁.kind = .coupled → |sd₁.a| ≤ lam)
    (hlC : 2 * lam * C ≤ 1 / 2) :
    ‖sd₁.rExact - sd₂.rExact‖ ≤ 4 * ‖e₁.rExact - e₂.rExact‖ := by
  have hpre : ∀ ξ₁ ξ₂ p₁ p₂,
      (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e₁) ξ₁) p₁).rExact -
        (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e₂) ξ₂) p₂).rExact =
        e₁.rExact - e₂.rExact := by
    intro ξ₁ ξ₂ p₁ p₂
    change (preconvertSite (H.clock s) e₁).rExact - (preconvertSite (H.clock s) e₂).rExact = _
    have ht : (H.clock s : ℂ) ≠ 0 := by exact_mod_cast (H.clock_pos s).ne'
    by_cases hc : e₁.kind = .coupled
    · have hc2 : e₂.kind = .coupled := hke ▸ hc
      unfold preconvertSite
      rw [ite_eq_left hc, ite_eq_left hc2]
      dsimp only
      rw [ha, hS]
      field_simp
      ring
    · have hc2 : e₂.kind ≠ .coupled := hke ▸ hc
      rw [preconvertSite_of_ne _ _ hc, preconvertSite_of_ne _ _ hc2]
  have hle : ‖e₁.rExact - e₂.rExact‖ ≤ 4 * ‖e₁.rExact - e₂.rExact‖ := by
    linarith [norm_nonneg (e₁.rExact - e₂.rExact)]
  have hauxk : ∀ (e : SiteData) (ξ p : Bool), e.kind ≠ .terminal →
      (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).kind = .auxiliary := by
    intro e ξ p he
    change (preconvertSite (H.clock s) e).kind = _
    by_cases hc : e.kind = .coupled
    · unfold preconvertSite; rw [ite_eq_left hc]
    · rw [preconvertSite_of_ne _ _ hc]
      cases h : e.kind
      · exact absurd h hc
      · rfl
      · exact absurd h he
  cases h1 with
  | old hk1 => exact absurd hk1 hn
  | fresh hk1 ht p hp => exact absurd ht ht1
  | term hk1 sd h1 h3 => exact absurd h1 hn
  | coup hk1 ht p hl =>
    cases h2 with
    | old hk2 => exact absurd (hk.trans hk2) hn
    | fresh hk2 ht p hp => exact absurd ht ht2
    | term hk2 sd h1 h3 => exact absurd (hk.trans h1) hn
    | aux hk2 ht ξ p hp =>
      rw [hauxk _ _ _ hk2] at hk
      exact absurd (hk1.symm.trans hk) (by decide)
    | coup hk2 ht' p' hl' =>
      have ha' := has hk1
      have ha0 := hae hk1
      set a' : ℝ := Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1) with hA
      change |a'| ≤ lam at ha'
      change ‖e₁.rExact / (1 - ((a' - e₁.a : ℝ) : ℂ) * e₁.rExact) -
        e₂.rExact / (1 - ((a' - e₂.a : ℝ) : ℂ) * e₂.rExact)‖ ≤ _
      rw [← ha]
      set D : ℝ := a' - e₁.a with hD
      have hDl : |D| ≤ 2 * lam := (abs_sub _ _).trans (by linarith)
      have hden : ∀ r : ℂ, ‖r‖ ≤ C → 1 / 2 ≤ ‖1 - (D : ℂ) * r‖ := by
        intro r hr
        have h3 : ‖(D : ℂ) * r‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul hDl hr (norm_nonneg _) ((abs_nonneg _).trans hDl)).trans hlC
        have h4 := norm_sub_norm_le (1 : ℂ) ((D : ℂ) * r)
        rw [norm_one] at h4
        linarith
      have d1 := hden _ hr1
      have d2 := hden _ hr2
      have n1 : 1 - (D : ℂ) * e₁.rExact ≠ 0 := fun h0 => by rw [h0, norm_zero] at d1; norm_num at d1
      have n2 : 1 - (D : ℂ) * e₂.rExact ≠ 0 := fun h0 => by rw [h0, norm_zero] at d2; norm_num at d2
      have e3 : e₁.rExact / (1 - (D : ℂ) * e₁.rExact) - e₂.rExact / (1 - (D : ℂ) * e₂.rExact) =
          (e₁.rExact - e₂.rExact) / ((1 - (D : ℂ) * e₁.rExact) * (1 - (D : ℂ) * e₂.rExact)) := by
        rw [div_sub_div _ _ n1 n2]; congr 1; ring
      have hprod : 1 / 4 ≤ ‖1 - (D : ℂ) * e₁.rExact‖ * ‖1 - (D : ℂ) * e₂.rExact‖ := by nlinarith
      rw [e3, norm_div, norm_mul, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (e₁.rExact - e₂.rExact)]
  | aux hk1 ht ξ p hp =>
    cases h2 with
    | old hk2 => exact absurd (hk.trans hk2) hn
    | fresh hk2 ht p hp => exact absurd ht ht2
    | term hk2 sd h1 h3 => exact absurd (hk.trans h1) hn
    | coup hk2 ht' p' hl' =>
      rw [hauxk _ _ _ hk1] at hk
      exact absurd (hk.trans hk2) (by decide)
    | aux hk2 ht' ξ' p' hp' => rw [hpre]; exact hle

lemma mem_next_iff {X : Type} {V : X → Type} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V}
    {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ} {i : Torus3D H.L} :
    i ∈ (execNextM D ω s st E).activeSet ↔ i ∈ (execSweepStateM D ω s st E).activeSet := Iff.rfl

variable {I : Incl P} {π : Par}

section Sweep

variable {X : Type} {V : X → Type} {Qx Qmx : FamPred H X V} {D : ExecDataM P H X V}
  {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ}
  {C_ord c_o : ℝ}

/-- **The displacement of the first reset on one cell**: its values at two energies differ by the stored
precision only. -/
theorem execZ_cell (hS : SigmaSmall P H π) (hO : SchedOK D ω s)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {C₁ : ℝ}
    (hmid : bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s + 1) ω (execNextM D ω s st_in)
      (execCutsM D ω s st_in prevCuts))
    (hCom : ∀ e ∈ Ioo P.u P.v, e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      TrialsCommitted (D.sched s) ω (D.dec ω s st_in e) (st_in e))
    {E e : ℝ} (hE : E ∈ Ioo P.u P.v) (hEn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (he : e ∈ Ioo P.u P.v) (hen : e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hc : Replay.sameCell (execCutsM D ω s st_in prevCuts) E e) {i : Torus3D H.L}
    (hi : i ∈ (execSweepStateM D ω s st_in E).activeSet)
    (hie : i ∈ (execSweepStateM D ω s st_in e).activeSet) :
    ‖execZM D ω s st_in E ⟨i, hi⟩ - execZM D ω s st_in e ⟨i, hie⟩‖ ≤ precBd H s := by
  have hFi : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hFm : FamRegular (s.val + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) := hmid.1.2
  have hEp := mem_execCuts_of_prev hEn
  have hep := mem_execCuts_of_prev hen
  have hcp : Replay.sameCell prevCuts E e := GapC.sameCell_mono Finset.subset_union_left hc
  have legI : ∀ x ∈ Ioo P.u P.v, x ∉ (prevCuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in x) ∧ (st_in x).t = H.clock s := fun x hx hn => by
    have h := (hin.1.1 x hx hn).1.buf
    exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩
  have legM : ∀ x ∈ Ioo P.u P.v, x ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st_in x) ∧
        (execNextM D ω s st_in x).t = H.clock (s + 1) := fun x hx hn => by
    have h := (hmid.1.1 x hx hn).1.buf
    exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩
  -- the site relation of the sweep at one energy
  have sw : ∀ x ∈ Ioo P.u P.v, x ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      i ∈ (execSweepStateM D ω s st_in x).activeSet → ∃ sd : SiteData, ∃ g t : Prop, ∃ m : ℝ,
        SwSite P H s ((st_in x).site i) (planSign ω s i) (planSign ω (s + 1) i) (fullOmegaTrueSign ω i)
          g t sd m ∧ ¬t ∧ ((execSweepStateM D ω s st_in x).site i).kind = sd.kind ∧
          ((execSweepStateM D ω s st_in x).site i).a = sd.a ∧
          ((execSweepStateM D ω s st_in x).site i).rExact = sd.rExact := by
    intro x hx hn hix
    have hn' := mem_execCuts_of_prev hn
    have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep (hin.1.1 x hx hn').1.buf hO.rule hO.seed
      (hFi.sign_cons x hx hn') (hin.2.aux x hx hn')
    have h := swInv_prefixAccM (D.sched s) ω (D.dec ω s st_in x) (st_in x) _ _ _ hO.valid hT
      (hCom x hx hn) _ le_rfl i
    rw [prefixAccM_length] at h
    obtain ⟨⟨h1, h2, -, h4⟩, -⟩ := markPending_core
      (sweepRunM (D.sched s) ω (D.dec ω s st_in x) (st_in x)).st
      (sweepRunM (D.sched s) ω (D.dec ω s st_in x) (st_in x)).guards i
    exact ⟨_, _, _, _, h, not_todoAt_end hO.valid i, h1, h2, h4⟩
  obtain ⟨sd₁, g₁, t₁, m₁, w1, n1, k1, a1, r1⟩ := sw E hE hEn hi
  obtain ⟨sd₂, g₂, t₂, m₂, w2, n2, k2, a2, r2⟩ := sw e he hen hie
  have hkk : sd₁.kind = sd₂.kind := by
    rw [← k1, ← k2]; exact hFm.kind_const E hE e he hc i
  have hnt : sd₁.kind ≠ .terminal := by rw [← k1]; exact (Finset.mem_filter.1 hi).2
  have hine : i ∈ (st_in E).activeSet := activeSet_sweepEndM_subset _ _ _ _ hi
  have hine' : i ∈ (st_in e).activeSet := activeSet_sweepEndM_subset _ _ _ _ hie
  have hCr : 0 ≤ P.C_r := P.hcr_pos.le.trans P.hcr_le
  have hlam : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hsmall : 2 * H.lam * P.C_r ≤ 1 / 2 := by have := hS.sweep.small; nlinarith
  have hlip := swSite_rExact w1 w2 n1 n2 hkk hnt (hFi.kind_const E hE e he hcp i)
    (hFi.a_const E hE e he hcp i) (hFi.stored_const E hE e he hcp i)
    ((legI E hE hEp).1.r_bounds i hine).2.2 ((legI e he hep).1.r_bounds i hine').2.2
    (fun hk => abs_le_lam H (by rw [(legI E hE hEp).2]; exact (H.clock_pos _).le)
      ((legI E hE hEp).1.coupled_cons i hine hk))
    (fun hk => by
      rw [← a1]
      exact abs_le_lam H (by rw [(legM E hE hEn).2]; exact (H.clock_pos _).le)
        ((legM E hE hEn).1.coupled_cons i hi (k1.trans hk))) hsmall
  rw [← r1, ← r2] at hlip
  have hd := rExact_cell hFi hE he hEp hep hcp hine fun x hx hn => (legI x hx hn).2
  have hm := rExact_cell hFm hE he hEn hen hc hi fun x hx hn => (legM x hx hn).2
  have q1 : ((execNextM D ω s st_in E).site i).rExact =
      ((execSweepStateM D ω s st_in E).site i).rExact + execZM D ω s st_in E ⟨i, hi⟩ := dite_eq_left hi
  have q2 : ((execNextM D ω s st_in e).site i).rExact =
      ((execSweepStateM D ω s st_in e).site i).rExact + execZM D ω s st_in e ⟨i, hie⟩ := dite_eq_left hie
  have q3 : execZM D ω s st_in E ⟨i, hi⟩ - execZM D ω s st_in e ⟨i, hie⟩ =
      (((execNextM D ω s st_in E).site i).rExact - ((execNextM D ω s st_in e).site i).rExact) -
      (((execSweepStateM D ω s st_in E).site i).rExact -
        ((execSweepStateM D ω s st_in e).site i).rExact) := by rw [q1, q2]; ring
  rw [q3]
  have ht0 := pow_nonneg (H.clock_pos (s.val + 1)).le (5000 : ℕ)
  refine (norm_sub_le _ _).trans ?_
  unfold precBd
  linarith

end Sweep

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- **The first reset of the finished run is small at every energy off the cuts, at every active site.** -/
theorem root_small (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ))
    (i : {i // i ∈ (execSweepStateM (Ex3 z T) ω s st_in E).activeSet}) :
    ‖execZM (Ex3 z T) ω s st_in E i‖ ≤ budget3 z.H exp3 k.Cθ s + precBd z.H s := by
  obtain ⟨e, he, hen, hc, hroot⟩ := rootAt_cell L h1 h2 h3 h4 hin hE hn i.2
  have hmid := stageMap3 L h1 h2 h3 h4 ω s st_in prevCuts hin
  have hFm : FamRegular (s.val + 1) ω (execNextM (Ex3 z T) ω s st_in)
    (execCutsM (Ex3 z T) ω s st_in prevCuts) := hmid.1.2
  have hie : i.1 ∈ (execSweepStateM (Ex3 z T) ω s st_in e).activeSet := by
    have h := hFm.activeSet_const hE he hc
    have h' := mem_next_iff.2 i.2
    rw [h] at h'
    exact mem_next_iff.1 h'
  have hO : SchedOK (Ex3 z T) ω s := schedOK_stored ω s
  have hCom := (stageInS3 L h1 h2 h3 h4 hin).committed
  have hcell := execZ_cell (P := z.P) (H := z.H) z.facts.small hO hin hmid hCom hE hn he hen hc i.2 hie
  have h5 := hroot.small ⟨i.1, hie⟩
  have h6 := norm_sub_norm_le (execZM (Ex3 z T) ω s st_in E i) (execZM (Ex3 z T) ω s st_in e ⟨i.1, hie⟩)
  linarith

end Run

end

end Anderson3D.Bdry
