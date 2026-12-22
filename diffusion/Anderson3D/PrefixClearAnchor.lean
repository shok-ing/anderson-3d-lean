import Anderson3D.PrefixClearStep
import Anderson3D.PrefixClearCtx
import Anderson3D.PrefixRuleClear
import Anderson3D.PrefixLimEnd

/-!
# The decision of an anchor along the limit

* `StageNums` : the numbers of a clearing stage: `CtxNums`, the rounded radii, the constants.
* `cell_ends` : the ends of the input cell of an energy which is not a cut are stable, with values in the set of energies.
* `decOK_stable` : the test of the anchor is stable, from its form `DecForm` for the run.
* `anchor_stable` : cuts and decision of the anchor are stable, with the results of the heat box.
* `anchorLaw` : `AnchorLaw` for the clearing data of the run.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.ResetGeom Anderson3D.GapBIn Anderson3D.GapLoc
open Anderson3D.AdaptiveHeat Anderson3D.HeatExec Anderson3D.HeatDynamics Anderson3D.Multiscale Anderson3D.GapB
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixCommit
open AndersonTools AndersonTools.Freedman

noncomputable section

/-! ## 1. Small facts -/

section Small

variable {X S S' : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}

lemma CtxNums.mono {t lam tf Ab cD Ci : ℝ → X → ℝ} (h : CtxNums l C t lam tf Ab cD Ci) (hC : C' ⊆ C) : CtxNums l C' t lam tf Ab cD Ci :=
  ⟨h.t.mono hC, fun κ hκ => h.t0 κ (hC hκ), fun κ hκ => h.cD κ (hC hκ), h.lam.mono hC, fun κ hκ => h.gap κ (hC hκ), h.tf.mono hC,
    h.Ab.mono hC, h.late.mono hC, h.J.mono hC, h.N.mono hC, h.Mi.mono hC, h.Mc.mono hC, h.hop.mono hC, fun m => (h.s4 m).mono hC,
    fun m => (h.s5 m).mono hC, fun m => (h.s9 m).mono hC, fun m => (h.sr m).mono hC, fun m => (h.sT m).mono hC⟩

lemma CtxNums.res {G : ℝ → X → Prop} {t lam tf Ab cD Ci : ℝ → X → ℝ} (h : CtxNums l C t lam tf Ab cD Ci) :
    CtxNums (resF l C G) C (fun _ p => t p.1.1 p.1.2) (fun _ p => lam p.1.1 p.1.2) (fun _ p => tf p.1.1 p.1.2) (fun _ p => Ab p.1.1 p.1.2)
      (fun _ p => cD p.1.1 p.1.2) fun _ p => Ci p.1.1 p.1.2 where
  t := tame_res h.t
  t0 κ hκ := let ⟨c, hc, h1⟩ := h.t0 κ hκ; ⟨c, hc, ev_to_res hκ (Q := fun κ x => c ≤ t κ x) h1⟩
  cD κ hκ := let ⟨c, hc, h1⟩ := h.cD κ hκ; ⟨c, hc, ev_to_res hκ (Q := fun κ x => c ≤ cD κ x * t κ x) h1⟩
  lam := tame_res h.lam
  gap κ hκ := let ⟨c, hc, h1⟩ := h.gap κ hκ; ⟨c, hc, ev_to_res hκ (Q := fun κ x => c ≤ lam κ x ^ 2 - t κ x) h1⟩
  tf := tame_res h.tf
  Ab := tame_res h.Ab
  late := stable_res h.late
  J := stable_res h.J
  N := stable_res h.N
  Mi := stable_res h.Mi
  Mc := stable_res h.Mc
  hop := stable_res h.hop
  s4 m := stable_res (h.s4 m)
  s5 m := stable_res (h.s5 m)
  s9 m := stable_res (h.s9 m)
  sr m := stable_res (h.sr m)
  sT m := stable_res (h.sT m)

lemma stableIn_prod {K' : Set S'} {d : ℝ → X → S} {d' : ℝ → X → S'} (h : StableOn l C d) (h' : StableIn l C K' d') :
    StableIn l C (univ ×ˢ K') fun κ x => (d κ x, d' κ x) :=
  let ⟨B, hB, h⟩ := h; let ⟨B', hB', h'⟩ := h'
  ⟨B ∪ B', hB.union hB', fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ fun h => hn (.inl h); let ⟨s', h0, hs'⟩ := h' κ hκ fun h => hn (.inr h)
    ⟨(s, s'), ⟨mem_univ _, h0⟩, by filter_upwards [hs, hs'] with x h1 h2; rw [h1, h2]⟩⟩

/-- **The ends of the input cell** of an energy which is not a cut. -/
theorem cell_ends [∀ κ, NeBot (l κ)] (h𝓔 : Energies u v 𝓔) {P : ℝ → X → ScaleParams} (hu : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).u = u)
    (hv : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).v = v) {U : ℝ → X → Finset ℝ} (hU : CutsBand l C u v 𝓔 U) {e : ℝ} (he : e ∈ Ioo u v)
    (hn : ∀ κ ∈ C, ∀ᶠ x in l κ, e ∉ U κ x) :
    StableIn l C (𝓔 ×ˢ 𝓔) fun κ x => (kLo (P κ x) (cellOf (U κ x) e), kHi (P κ x) (cellOf (U κ x) e)) := by
  obtain ⟨B, hB, h⟩ := hU
  refine ⟨B, hB, fun κ hκ hκB => ?_⟩
  obtain ⟨F, hF, hx⟩ := h κ hκ hκB
  have key : ∀ᶠ x in l κ, (kLo (P κ x) (cellOf (U κ x) e), kHi (P κ x) (cellOf (U κ x) e)) =
      (sInf (cellOf F e ∩ Ioo u v), sSup (cellOf F e ∩ Ioo u v)) := by
    filter_upwards [hx, hu κ hκ, hv κ hκ] with x h1 h2 h3
    have h4 : cellOf (U κ x) e ∩ Ioo u v = cellOf F e ∩ Ioo u v := by
      ext a
      refine and_congr_left fun ha => ?_
      rw [← h1]; exact (sameCell_band he ha).symm
    unfold kLo kHi
    rw [h2, h3, h4]
  refine ⟨_, ?_, key⟩
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := (key.and (hx.and ((hu κ hκ).and ((hv κ hκ).and (hn κ hκ))))).exists
  rw [← h0]
  obtain ⟨⟨h5, h6⟩, -⟩ := cell_of_sameCell (P := P κ x) (U := U κ x) (E := e) (by rw [h2, h3]; exact he) h4
  have hmem : ∀ c ∈ U κ x, u < c → c < v → c ∈ 𝓔 := fun c hc h7 h8 => hF (by rw [← h1]; exact mem_bandF.2 ⟨hc, h7, h8⟩)
  have hlo : kLo (P κ x) (cellOf (U κ x) e) ∈ insert u ((U κ x).filter fun c => u < c ∧ c < v) := by
    have h7 := h5
    unfold cellIdx at h7
    rw [h2, h3] at h7
    exact h7
  have hlo' : u ≤ kLo (P κ x) (cellOf (U κ x) e) ∧ kLo (P κ x) (cellOf (U κ x) e) ∈ 𝓔 := by
    rcases Finset.mem_insert.1 hlo with h | h
    · rw [h]; exact ⟨le_rfl, h𝓔.left⟩
    · obtain ⟨h7, h8, h9⟩ := Finset.mem_filter.1 h
      exact ⟨h8.le, hmem _ h7 h8 h9⟩
  refine ⟨hlo'.2, ?_⟩
  have h7 := cellEnd_mem (P κ x) (U κ x) (kLo (P κ x) (cellOf (U κ x) e))
  change kHi (P κ x) (cellOf (U κ x) e) ∈ 𝓔
  have h6' : kHi (P κ x) (cellOf (U κ x) e) = cellEnd (P κ x) (U κ x) (kLo (P κ x) (cellOf (U κ x) e)) := h6
  rw [h6']
  rcases Finset.mem_insert.1 h7 with h | h
  · rw [h, h3]; exact h𝓔.right
  · obtain ⟨h8, h9, h10⟩ := Finset.mem_filter.1 h
    exact hmem _ h8 (hlo'.1.trans_lt h9) (h10.trans_eq h3)

lemma cuts_of_stable [∀ κ, NeBot (l κ)] {A : ℝ → X → Finset ℝ} (hA : StableOn l C A)
    (hs : CE C fun κ => ∀ᶠ x in l κ, (A κ x : Set ℝ) ⊆ 𝓔) : CutsBand l C u v 𝓔 A := by
  obtain ⟨B, hB, h1⟩ := hA
  obtain ⟨B', hB', h2⟩ := hs
  refine ⟨B ∪ B', hB.union hB', fun κ hκ hn => ?_⟩
  obtain ⟨F, hF⟩ := h1 κ hκ fun h => hn (.inl h)
  obtain ⟨x, h3, h4⟩ := (hF.and (h2 κ hκ fun h => hn (.inr h))).exists
  exact ⟨bandF u v F, fun c hc => h4 (by rw [h3]; exact (mem_bandF.1 (Finset.mem_coe.1 hc)).1), hF.mono fun x hx => congrArg (bandF u v) hx⟩

end Small

/-! ## 2. The stage -/

section Stage

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}
  {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {PC : ℝ → X → Type} {PV : ∀ κ x, PC κ x → Type}

/-- **The numbers of a clearing stage.** `ρ`, `rc`, `ri`, `rn` are the radii of `CtxAt`. -/
structure StageNums (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (H : ∀ κ x, HorizonConfig (P κ x)) (s : ∀ κ x, Fin (H κ x).m) (B0 : ℝ → X → ℕ)
    (Kc : ℝ → X → ℝ) (σ : ℝ) (ρ rc ri rn : ℕ) : Prop where
  sub : C ⊆ Ioi 0
  fac : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ
  hu : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).u = u
  hv : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).v = v
  hσ : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).σ = σ
  B0 : StableOn l C B0
  nums : CtxNums l C (fun κ x => (H κ x).clock ((s κ x).val + 1)) (fun κ x => (H κ x).lam) (fun κ x => (H κ x).clock (H κ x).m)
    (fun κ x => heatEntryABound (P κ x)) (fun κ x => heatEntryCD (P κ x)) fun κ x => heatEntryCin (P κ x)
  K : TameOn l C Kc
  K0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ Kc κ x
  rad : ∀ κ ∈ C, ∀ᶠ x in l κ, clearingRConn ((H κ x).clock ((s κ x).val + 1)) = rc ∧ clearingRInner ((H κ x).clock ((s κ x).val + 1)) = ri ∧
    ⌊2 * (H κ x).clock ((s κ x).val + 1) ^ (-4 : ℝ)⌋₊ = rn ∧ PrefixRule.clearRad (H κ x) (s κ x) = ρ
  nu : ∀ m : ℕ, StableOn l C fun κ x => decide ((m : ℝ) ≤ (H κ x).clock ((s κ x).val + 1) ^ (-nuPar))
  J : StableOn l C fun κ x => decide ((s κ x).val + 1 ≤ (H κ x).J_clear)
  big : ∀ n : ℕ, ∀ κ ∈ C, ∀ᶠ x in l κ, n < (H κ x).L

variable {s : ∀ κ x, Fin (H κ x).m} {B0 : ℝ → X → ℕ} {K : ℝ → X → ℝ} {σ : ℝ} {ρ rc ri rn : ℕ}

/-- States of the run. -/
abbrev Prs (H : ∀ κ x, HorizonConfig (P κ x)) : Type _ := ∀ κ x, (Torus3D (H κ x).L → Finset ℝ) × (ℝ → Torus3D (H κ x).L → SRec)

/-- Records which the anchor at `c` reads at the energy `e`. -/
def rcA {P : ScaleParams} {H : HorizonConfig P} (s : Fin H.m) (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (c : P3) (e : ℝ) :
    Torus3D H.L → SiteRec := cutRec H s (ph H.L c) fun y => toSiteRec (p.2 e y)

/-- Input cuts of the anchor at `c`. -/
def inA {P : ScaleParams} {H : HorizonConfig P} (s : Fin H.m) (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (c : P3) : Finset ℝ :=
  (recBall H s (ph H.L c)).biUnion p.1

/-- **The form of the test of an anchor** for records of the run. -/
def DecForm {P : ScaleParams} {H : HorizonConfig P} (B0 : ℕ) (s : Fin H.m) (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (c : P3)
    (e : ℝ) : Prop :=
  DecOK P H B0 s (ph H.L c) (rcA s p c e) (kLo P (cellOf (inA s p c) e)) (kHi P (cellOf (inA s p c) e)) ↔
    s.val + 1 ≤ H.J_clear ∧ ph H.L c ∈ recPend (rcA s p c e) ∧ ph H.L c = compAnchor (recCore (rcA s p c e) (H.clock (s.val + 1)) (ph H.L c)) ∧
      ((recCore (rcA s p c e) (H.clock (s.val + 1)) (ph H.L c)).card : ℝ) ≤ H.clock (s.val + 1) ^ (-nuPar)

section OneMember

variable {P : ScaleParams} {H : HorizonConfig P} {s : Fin H.m} {p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {c : P3} {e : ℝ}
  {ρ N : ℕ}

lemma mem_ball (hL : 18 * N < H.L) (hρ : PrefixRule.clearRad H s = ρ) {z : P3} (hz : z ∈ cube c N) :
    ph H.L z ∈ recBall H s (ph H.L c) ↔ d1 c z ≤ ρ := by
  rw [PrefixRule.mem_recBall_iff, hρ, chart_d1 0 hL (self_mem_cube c N) hz]

lemma rcA_eq (hL : 18 * N < H.L) (hρ : PrefixRule.clearRad H s = ρ) {z : P3} (hz : z ∈ cube c N) :
    rcA s p c e (ph H.L z) = if d1 c z ≤ ρ then toSiteRec (p.2 e (ph H.L z)) else ⟨.auxiliary, 0, 0, false⟩ := by
  unfold rcA cutRec
  simp only [mem_ball hL hρ hz]

lemma rcA_mem_ball {x : Torus3D H.L} (h : rcA s p c e x ≠ ⟨.auxiliary, 0, 0, false⟩) : x ∈ recBall H s (ph H.L c) := by
  by_contra hn
  exact h (by unfold rcA cutRec; exact ite_eq_right hn)

/-- Positions of the cube with a site in `A`. -/
def posIn (c : P3) (ρ : ℕ) {L : ℕ} (A : Finset (Torus3D L)) : Finset P3 := (cube c ρ).filter fun z => ph L z ∈ A

lemma posIn_sub {L : ℕ} (A : Finset (Torus3D L)) : posIn c ρ A ⊆ cube c ρ := Finset.filter_subset _ _

lemma posIn_image (hρ : PrefixRule.clearRad H s = ρ) {A : Finset (Torus3D H.L)} (hA : A ⊆ recBall H s (ph H.L c)) :
    A = (posIn c ρ A).image (ph H.L) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := exists_pos 0 (hρ ▸ PrefixRule.mem_recBall_iff.1 (hA hx))
    exact ⟨w, Finset.mem_filter.2 ⟨mem_cube.2 hw, hx⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (Finset.mem_filter.1 hw).2

lemma pend_sub : recPend (rcA s p c e) ⊆ recBall H s (ph H.L c) := fun x hx => rcA_mem_ball fun h => by
  have h1 := (Finset.mem_filter.1 hx).2.2
  rw [h] at h1; exact absurd h1 Bool.false_ne_true

lemma term_sub : recTerm (rcA s p c e) ⊆ recBall H s (ph H.L c) := fun x hx => rcA_mem_ball fun h => by
  have h1 := (Finset.mem_filter.1 hx).2
  rw [h] at h1; exact absurd h1 (by simp)

/-- The conditions of the test in positions. -/
lemma decForm_pos {B0 : ℕ} (h : DecForm B0 s p c e) (hL : 18 * ρ < H.L) (hρ : PrefixRule.clearRad H s = ρ) {rc : ℕ}
    (hrc : clearingRConn (H.clock (s.val + 1)) = rc) {S : Finset P3} (hS : posIn c ρ (recPend (rcA s p c e)) = S) :
    DecOK P H B0 s (ph H.L c) (rcA s p c e) (kLo P (cellOf (inA s p c) e)) (kHi P (cellOf (inA s p c) e)) ↔
      s.val + 1 ≤ H.J_clear ∧ (c ∈ S ∧ IsAnc (coreP S rc c) c) ∧ ((coreP S rc c).card : ℝ) ≤ H.clock (s.val + 1) ^ (-nuPar) := by
  have hSc : S ⊆ cube c ρ := hS ▸ posIn_sub _
  have h1 : recPend (rcA s p c e) = S.image (ph H.L) := by rw [← hS]; exact posIn_image hρ pend_sub
  have h2 : ph H.L c ∈ recPend (rcA s p c e) ↔ c ∈ S := by rw [h1]; exact mem_image_chart 0 hL hSc (self_mem_cube c _)
  have h3 : recCore (rcA s p c e) (H.clock (s.val + 1)) (ph H.L c) = (coreP S rc c).image (ph H.L) := by
    unfold recCore
    rw [h1, hrc]; exact pendComp_chart 0 hL hSc rc (self_mem_cube c _)
  have h4 : coreP S rc c ⊆ cube c ρ := (coreZ_sub _ _ _).trans hSc
  unfold DecForm at h
  rw [h, h2, h3, Finset.card_image_of_injOn fun x hx y hy hxy => chart_inj 0 hL (h4 hx) (h4 hy) hxy, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hc => and_congr_left fun _ => compAnchor_chart 0 hL h4 ⟨c, ?_⟩ (self_mem_cube c _)
  classical
  unfold coreP coreZ
  exact Finset.mem_filter.2 ⟨hc, .refl⟩

end OneMember

/-! ## 3. The pattern -/

section Pattern

variable {p : Prs H} {c : P3} {e : ℝ}

/-- What the anchor reads converges. -/
structure ReadOK (l : ℝ → Filter X) (C : Set ℝ) (N : ℕ) (c : P3) (e : ℝ) (p : Prs H) (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PC κ x) (PV κ x)) :
    Prop where
  recs : ∀ z ∈ cube c N, RecOn l C fun κ x => (p κ x).2 e (ph _ z)
  sign : ∀ z ∈ cube c N, StableOn l C fun κ x => fullOmegaTrueSign (ω κ x) (ph _ z)

variable {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PC κ x) (PV κ x)} {N : ℕ}

lemma rcA_ev (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) {z : P3} (hz : z ∈ cube c N) : ∀ κ ∈ C, ∀ᶠ x in l κ,
    rcA (s κ x) (p κ x) c e (ph _ z) = if d1 c z ≤ ρ then toSiteRec ((p κ x).2 e (ph _ z)) else ⟨.auxiliary, 0, 0, false⟩ := fun κ hκ => by
  filter_upwards [hs.big (18 * N) κ hκ, hs.rad κ hκ] with x h1 h2 using rcA_eq h1 h2.2.2.2 hz

theorem rcA_rec (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hr : ReadOK l C N c e p ω) {z : P3} (hz : z ∈ cube c N) :
    StableOn l C (fun κ x => (rcA (s κ x) (p κ x) c e (ph _ z)).kind) ∧ StableOn l C (fun κ x => (rcA (s κ x) (p κ x) c e (ph _ z)).pending) ∧
      TameOn l C (fun κ x => (rcA (s κ x) (p κ x) c e (ph _ z)).a) ∧ TameOn l C fun κ x => (rcA (s κ x) (p κ x) c e (ph _ z)).r := by
  have h := rcA_ev (p := p) (e := e) hs hz
  by_cases hd : d1 c z ≤ ρ
  · simp only [ite_eq_left hd] at h
    exact ⟨(hr.recs z hz).kind.congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx]; rfl,
      (hr.recs z hz).pending.congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx]; rfl,
      (hr.recs z hz).a.congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx]; rfl,
      (hr.recs z hz).rStored.congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx]; rfl⟩
  · simp only [ite_eq_right hd] at h
    exact ⟨(stableOn_const SiteKind.auxiliary).congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx],
      (stableOn_const false).congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx],
      (TameOn.const (0 : ℝ)).congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx],
      (TameOn.const (0 : ℂ)).congr fun κ hκ => (h κ hκ).mono fun x hx => by rw [hx]⟩

lemma posIn_stable {A : ∀ κ x, Finset (Torus3D (H κ x).L)} (h : ∀ z ∈ cube c ρ, StableOn l C fun κ x => decide (ph _ z ∈ A κ x)) :
    StableOn l C fun κ x => posIn c ρ (A κ x) := by
  classical
  refine ((StableOn.pi fun i : {z // z ∈ cube c ρ} => h i.1 i.2).map fun T =>
    ((cube c ρ).attach.filter fun i => T i = true).image Subtype.val).congr fun κ _ => .of_forall fun x => ?_
  ext z
  simp only [posIn, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, decide_eq_true_eq, Subtype.exists, exists_and_left,
    exists_prop, exists_eq_right_right]
  exact and_comm

/-- **Pending and terminal positions are stable.** -/
theorem pat_stable (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hr : ReadOK l C N c e p ω) (hN : ρ ≤ N) :
    StableOn l C fun κ x => (posIn c ρ (recPend (rcA (s κ x) (p κ x) c e)), posIn c ρ (recTerm (rcA (s κ x) (p κ x) c e))) := by
  refine (posIn_stable fun z hz => ?_).prodMk (posIn_stable fun z hz => ?_)
  · obtain ⟨h1, h2, -, -⟩ := rcA_rec hs hr (cube_mono hN hz)
    refine ((h1.prodMk h2).map fun q => decide (q.1 ≠ .terminal ∧ q.2 = true)).congr fun κ _ => .of_forall fun x => decide_eq_decide.2 ?_
    unfold recPend
    rw [Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ _)).symm
  · refine ((rcA_rec hs hr (cube_mono hN hz)).1.map fun q => decide (q = .terminal)).congr fun κ _ => .of_forall fun x => decide_eq_decide.2 ?_
    unfold recTerm
    rw [Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ _)).symm

open Classical in
/-- **The test of the anchor is stable.** -/
theorem decOK_stable (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hr : ReadOK l C N c e p ω) (hN : ρ ≤ N)
    (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, DecForm (B0 κ x) (s κ x) (p κ x) c e) :
    StableOn l C fun κ x => decide (DecOK (P κ x) (H κ x) (B0 κ x) (s κ x) (ph _ c) (rcA (s κ x) (p κ x) c e)
      (kLo (P κ x) (cellOf (inA (s κ x) (p κ x) c) e)) (kHi (P κ x) (cellOf (inA (s κ x) (p κ x) c) e))) := by
  refine (StableOn.bind ((pat_stable hs hr hN).map Prod.fst) (G := fun S κ x => decide ((s κ x).val + 1 ≤ (H κ x).J_clear ∧
    (c ∈ S ∧ IsAnc (coreP S rc c) c) ∧ ((coreP S rc c).card : ℝ) ≤ (H κ x).clock ((s κ x).val + 1) ^ (-nuPar))) fun S => ?_).congr
    fun κ hκ => ?_
  · refine (((hs.J.prodMk (hs.nu (coreP S rc c).card)).map fun q => decide (q.1 = true ∧ (c ∈ S ∧ IsAnc (coreP S rc c) c) ∧ q.2 = true)).mono
      fun κ hκ => hκ.1).congr fun κ _ => .of_forall fun x => decide_eq_decide.2 ?_
    simp only [decide_eq_true_eq]
  · filter_upwards [hd κ hκ, hs.big (18 * ρ) κ hκ, hs.rad κ hκ] with x h1 h2 h3
    exact decide_eq_decide.2 (decForm_pos h1 h2 h3.2.2.2 h3.1 rfl).symm

end Pattern

/-! ## 4. The decision -/

section Decision

/-- Cuts which the anchor adds. -/
def cutsA {P : ScaleParams} {H : HorizonConfig P} {PC : Type} {PV : PC → Type} (B0 : ℕ) (s : Fin H.m)
    (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (ω : FullOmega H.L H.m PC PV) (c : P3) (e : ℝ) : Finset ℝ :=
  decCuts P H B0 s (ph H.L c) ω (fun y => toSiteRec (p.2 e y)) (cellOf (inA s p c) e)

/-- Decision of the anchor. -/
def decA {P : ScaleParams} {H : HorizonConfig P} {PC : Type} {PV : PC → Type} (B0 : ℕ) (K : ℝ) (s : Fin H.m)
    (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (ω : FullOmega H.L H.m PC PV) (c : P3) (e : ℝ) : HeatDecision H.L :=
  decAt P H B0 K s (ph H.L c) ω (fun y => toSiteRec (p.2 e y)) (cellOf (inA s p c) e) e

/-- Contexts of the anchor. -/
def ctxsA {P : ScaleParams} {H : HorizonConfig P} {PC : Type} {PV : PC → Type} (B0 : ℕ) (s : Fin H.m)
    (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (ω : FullOmega H.L H.m PC PV) (c : P3) (e : ℝ) : Finset (HeatExecCtx H.L) :=
  decCtxs P H B0 s (ph H.L c) ω (fun y => toSiteRec (p.2 e y)) (cellOf (inA s p c) e)

variable [∀ κ, NeBot (l κ)] {p : Prs H} {c : P3} {e : ℝ} {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PC κ x) (PV κ x)}

/-- **Cuts and decision for one context family** whose records converge. -/
theorem ctx_stable (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hr : ReadOK l C (ρ + ri + 1) c e p ω) {S T : Finset P3} {a₀ b₀ : ℝ}
    {ctx : ∀ κ x, HeatExecCtx (H κ x).L}
    (h : ∀ κ x, CtxAt (s κ x).val (B0 κ x) c S T ρ rc ri rn (rcA (s κ x) (p κ x) c e) (coreVals (s κ x).val (ph _ c) (rcA (s κ x) (p κ x) c e) (ω κ x))
      a₀ b₀ (ctx κ x)) {z : P3} (hz : z ∈ cube c (ρ + ri + 1)) :
    StableOn l C fun κ x => (heatCuts (ctx κ x) (reps (ctx κ x) (ω κ x)),
      decide (ph _ z ∈ (ctxDec (K κ x) (ctx κ x) (reps (ctx κ x) (ω κ x)) e).V), decide (ph _ z ∈ (ctxDec (K κ x) (ctx κ x) (reps (ctx κ x) (ω κ x)) e).F)) := by
  classical
  have hT : TCtx l C ctx (fun κ x => (h κ x).eC) a₀ b₀ := by
    refine tctx_of h hs.sub hs.fac hs.B0 hs.nums (fun z hz => (rcA_rec hs hr (boxP_sub hz)).2.2.1) (fun z hz => (rcA_rec hs hr (boxP_sub hz)).2.2.2)
      fun z hz => ?_
    have h1 : ∀ κ x, coreVals (s κ x).val (ph _ c) (rcA (s κ x) (p κ x) c e) (ω κ x) (ph _ z) =
        if z ∈ coreP S rc c then (P κ x).σ * Anderson3D.signVal (fullOmegaTrueSign (ω κ x) (ph _ z)) else 0 := fun κ x => by
      have h2 : ph (H κ x).L z ∈ recCore (rcA (s κ x) (p κ x) c e) ((H κ x).clock ((s κ x).val + 1)) (ph _ c) ↔ z ∈ coreP S rc c := by
        rw [(h κ x).rec_core]; exact mem_image_chart 0 (h κ x).big (h κ x).core_sub (boxP_sub hz)
      unfold coreVals
      by_cases h3 : z ∈ coreP S rc c
      · rw [ite_eq_left (h2.2 h3), ite_eq_left h3]
      · rw [ite_eq_right fun h4 => h3 (h2.1 h4), ite_eq_right h3]
    by_cases h3 : z ∈ coreP S rc c
    · refine ((hr.sign z (boxP_sub hz)).tame.map_continuous (g := fun b : Bool => σ * Anderson3D.signVal b) continuous_of_discreteTopology).congr
        fun κ hκ => (hs.hσ κ hκ).mono fun x hx => ?_
      rw [h1, ite_eq_left h3, hx]
    · refine (TameOn.const (0 : ℝ)).congr fun κ _ => .of_forall fun x => ?_
      rw [h1, ite_eq_right h3]
  have hω : StableOn l C fun κ x => repC (h κ x).eC (reps (ctx κ x) (ω κ x)) := by
    refine StableOn.pi fun i => ?_
    by_cases hi : i.1 ∈ extP S T ρ rc ri rn c
    · refine (hr.sign i.1 (boxP_sub i.2)).congr fun κ _ => .of_forall fun x => ?_
      have h1 : ((h κ x).eC i).1 ∈ (ctx κ x).D.extCoords := ((h κ x).mem_ext i.2).2 hi
      unfold repC
      rw [dite_eq_left h1]; rfl
    · refine (stableOn_const false).congr fun κ _ => .of_forall fun x => ?_
      have h1 : ((h κ x).eC i).1 ∉ (ctx κ x).D.extCoords := fun h1 => hi (((h κ x).mem_ext i.2).1 h1)
      unfold repC
      rw [dite_eq_right h1]
  refine (heatCuts_fix hT hω).stable.prodMk ?_
  by_cases hzb : z ∈ boxP S T ρ rc ri c
  · exact (ctxDec_stable hT hω hs.K hs.K0 e).map fun T => (T.1 ⟨z, hzb⟩, T.2 ⟨z, hzb⟩)
  · refine (stableOn_const (false, false)).congr fun κ _ => .of_forall fun x => ?_
    have h1 : ph (H κ x).L z ∉ (ctx κ x).D.inp.Q := by
      rw [(h κ x).Q_eq, mem_image_chart 0 (h κ x).big boxP_sub hz]; exact hzb
    have h2 : ph (H κ x).L z ∉ (ctxDec (K κ x) (ctx κ x) (reps (ctx κ x) (ω κ x)) e).V ∪ (ctxDec (K κ x) (ctx κ x) (reps (ctx κ x) (ω κ x)) e).F := by
      rw [ctxDec_union]
      intro h3
      rcases Finset.mem_union.1 h3 with h3 | h3
      · exact h1 ((ctx κ x).D.inp.hA0_sub_Q ((ctx κ x).D.inp.hB_sub_A0 h3))
      · obtain ⟨h4, -⟩ := mem_T_ext.1 h3
        exact h1 ((ctx κ x).D.inp.hA0_sub_Q (Finset.mem_filter.1 (Finset.mem_sdiff.1 h4).1).1)
    rw [Finset.mem_union, not_or] at h2
    exact Prod.ext (decide_eq_false h2.1).symm (decide_eq_false h2.2).symm

omit [∀ κ, NeBot (l κ)] in
lemma StageNums.mono (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hC : C' ⊆ C) : StageNums l C' u v H s B0 K σ ρ rc ri rn :=
  ⟨hC.trans hs.sub, fun κ h => hs.fac κ (hC h), fun κ h => hs.hu κ (hC h), fun κ h => hs.hv κ (hC h), fun κ h => hs.hσ κ (hC h), hs.B0.mono hC,
    hs.nums.mono hC, hs.K.mono hC, let ⟨B, hB, h⟩ := hs.K0; ⟨B, hB, fun κ hκ => h κ (hC hκ)⟩, fun κ h => hs.rad κ (hC h),
    fun m => (hs.nu m).mono hC, hs.J.mono hC, fun n κ h => hs.big n κ (hC h)⟩

omit [∀ κ, NeBot (l κ)] in
lemma ReadOK.mono {N : ℕ} (hr : ReadOK l C N c e p ω) (hC : C' ⊆ C) : ReadOK l C' N c e p ω :=
  ⟨fun z hz => (hr.recs z hz).mono hC, fun z hz => (hr.sign z hz).mono hC⟩

/-- **Cuts and decision of the anchor are stable** at an energy which is not an input cut. -/
theorem anchor_stable (h𝓔 : Energies u v 𝓔) (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (hr : ReadOK l C (ρ + ri + 1) c e p ω)
    (he : e ∈ Ioo u v) (hin : CutsBand l C u v 𝓔 fun κ x => inA (s κ x) (p κ x) c) (hn : ∀ κ ∈ C, ∀ᶠ x in l κ, e ∉ inA (s κ x) (p κ x) c)
    (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, DecForm (B0 κ x) (s κ x) (p κ x) c e) {z : P3} (hz : z ∈ cube c (ρ + ri + 1)) :
    StableOn l C fun κ x => (cutsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e, decide (ph _ z ∈ (decA (B0 κ x) (K κ x) (s κ x) (p κ x) (ω κ x) c e).V),
      decide (ph _ z ∈ (decA (B0 κ x) (K κ x) (s κ x) (p κ x) (ω κ x) c e).F)) := by
  classical
  let Kc : ∀ κ x, Set ℝ := fun κ x => cellOf (inA (s κ x) (p κ x) c) e
  let d : ℝ → X → ((Finset P3 × Finset P3) × Bool) × ℝ × ℝ := fun κ x =>
    (((posIn c ρ (recPend (rcA (s κ x) (p κ x) c e)), posIn c ρ (recTerm (rcA (s κ x) (p κ x) c e))),
      decide (DecOK (P κ x) (H κ x) (B0 κ x) (s κ x) (ph _ c) (rcA (s κ x) (p κ x) c e) (kLo (P κ x) (Kc κ x)) (kHi (P κ x) (Kc κ x)))),
      (kLo (P κ x) (Kc κ x), kHi (P κ x) (Kc κ x)))
  have hd0 : StableIn l C (univ ×ˢ (𝓔 ×ˢ 𝓔)) d :=
    stableIn_prod ((pat_stable hs hr (by omega)).prodMk (decOK_stable hs hr (by omega) hd)) (cell_ends h𝓔 hs.hu hs.hv hin he hn)
  refine hd0.bindOn (countable_univ.prod (h𝓔.cnt.prod h𝓔.cnt)) (G := fun _ κ x =>
    (cutsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e, decide (ph _ z ∈ (decA (B0 κ x) (K κ x) (s κ x) (p κ x) (ω κ x) c e).V),
      decide (ph _ z ∈ (decA (B0 κ x) (K κ x) (s κ x) (p κ x) (ω κ x) c e).F))) fun q _ => ?_
  obtain ⟨⟨⟨S, T⟩, b⟩, a₀, b₀⟩ := q
  set C2 : Set ℝ := {κ ∈ C | ∀ᶠ x in l κ, d κ x = (((S, T), b), a₀, b₀)} with hC2
  have hsub : C2 ⊆ C := fun κ h => h.1
  cases b with
  | false =>
    refine (stableOn_const (∅, false, false)).congr fun κ hκ => hκ.2.mono fun x hx => ?_
    have h1 : ¬ DecOK (P κ x) (H κ x) (B0 κ x) (s κ x) (ph _ c) (rcA (s κ x) (p κ x) c e) (kLo (P κ x) (Kc κ x)) (kHi (P κ x) (Kc κ x)) :=
      of_decide_eq_false (congrArg (fun q => q.1.2) hx)
    have h2 : ctxsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e = ∅ := by unfold ctxsA decCtxs; exact ite_eq_right h1
    unfold cutsA decA
    rw [decCuts_empty h2, decAt_empty h2]
    simp
  | true =>
    let G : ℝ → X → Prop := fun κ x => ∃ ctx, ctxsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e = {ctx} ∧
      CtxAt (s κ x).val (B0 κ x) c S T ρ rc ri rn (rcA (s κ x) (p κ x) c e) (coreVals (s κ x).val (ph _ c) (rcA (s κ x) (p κ x) c e) (ω κ x)) a₀ b₀ ctx
    have hG : ∀ κ ∈ C2, ∀ᶠ x in l κ, G κ x := fun κ hκ => by
      filter_upwards [hκ.2, hs.big (18 * (ρ + ri + 1)) κ hκ.1, hs.rad κ hκ.1] with x hx h1 h2
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      obtain ⟨hx3, hx4⟩ := Prod.mk.inj hx1
      obtain ⟨hx5, hx6⟩ := Prod.mk.inj hx3
      obtain ⟨hx7, hx8⟩ := Prod.mk.inj hx2
      rcases decCtxs_cases (P κ x) (H κ x) (B0 κ x) (s κ x) (ph _ c) (ω κ x) (fun y => toSiteRec ((p κ x).2 e y)) (Kc κ x) with
        ⟨h3, -⟩ | ⟨-, ctx, h4, h5⟩
      · exact absurd (of_decide_eq_true hx4) h3
      · refine ⟨ctx, h4, ⟨?_, h1, ?_, ?_, ?_, ?_, h2.1, h2.2.1, h2.2.2.1⟩⟩
        · rw [hx7, hx8] at h5; exact h5
        · rw [← hx5]; exact posIn_image h2.2.2.2 pend_sub
        · rw [← hx6]; exact posIn_image h2.2.2.2 term_sub
        · rw [← hx5]; exact posIn_sub _
        · rw [← hx6]; exact posIn_sub _
    rcases C2.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; exact ⟨∅, countable_empty, fun κ hκ => absurd hκ (notMem_empty κ)⟩
    · have : ∀ κ, NeBot (resF l C2 G κ) := neBot_res hG (good_nonempty hG h0)
      have hs2 := hs.mono hsub
      have hs' : StageNums (P := fun _ q => P q.1.1 q.1.2) (resF l C2 G) C2 u v (fun _ q => H q.1.1 q.1.2) (fun _ q => s q.1.1 q.1.2)
          (fun _ q => B0 q.1.1 q.1.2) (fun _ q => K q.1.1 q.1.2) σ ρ rc ri rn :=
        { sub := hs2.sub
          fac := fun κ hκ => ev_to_res (G := G) hκ (Q := fun κ' x => (H κ' x).κ.val = κ) (hs2.fac κ hκ)
          hu := fun κ hκ => ev_to_res hκ (Q := fun κ x => (P κ x).u = u) (hs2.hu κ hκ)
          hv := fun κ hκ => ev_to_res hκ (Q := fun κ x => (P κ x).v = v) (hs2.hv κ hκ)
          hσ := fun κ hκ => ev_to_res hκ (Q := fun κ x => (P κ x).σ = σ) (hs2.hσ κ hκ)
          B0 := stable_res hs2.B0
          nums := hs2.nums.res
          K := tame_res hs2.K
          K0 := let ⟨B, hB, h⟩ := hs2.K0; ⟨B, hB, fun κ hκ hn => let ⟨a, ha, h1⟩ := h κ hκ hn
            ⟨a, ha, ev_to_res hκ (Q := fun κ x => a ≤ K κ x) h1⟩⟩
          rad := fun κ hκ => ev_to_res hκ (Q := fun κ x => clearingRConn ((H κ x).clock ((s κ x).val + 1)) = rc ∧
            clearingRInner ((H κ x).clock ((s κ x).val + 1)) = ri ∧ ⌊2 * (H κ x).clock ((s κ x).val + 1) ^ (-4 : ℝ)⌋₊ = rn ∧
            PrefixRule.clearRad (H κ x) (s κ x) = ρ) (hs2.rad κ hκ)
          nu := fun m => stable_res (hs2.nu m)
          J := stable_res hs2.J
          big := fun n κ hκ => ev_to_res hκ (Q := fun κ x => n < (H κ x).L) (hs2.big n κ hκ) }
      have hr' : ReadOK (P := fun _ q => P q.1.1 q.1.2) (H := fun _ q => H q.1.1 q.1.2) (PC := fun _ q => PC q.1.1 q.1.2)
          (PV := fun _ q => PV q.1.1 q.1.2) (resF l C2 G) C2 (ρ + ri + 1) c e (fun _ q => p q.1.1 q.1.2) fun _ q => ω q.1.1 q.1.2 :=
        ⟨fun z hz => let h1 := (hr.recs z hz).mono hsub
          ⟨stable_res h1.kind, stable_res h1.pending, stable_res h1.guard, stable_res h1.sign, tame_res h1.a, tame_res h1.ell, tame_res h1.rStored,
            tame_res h1.mass⟩, fun z hz => stable_res ((hr.sign z hz).mono hsub)⟩
      refine stable_of_res hG (ctx_stable (P := fun _ q => P q.1.1 q.1.2) (H := fun _ q => H q.1.1 q.1.2) (PC := fun _ q => PC q.1.1 q.1.2)
        (PV := fun _ q => PV q.1.1 q.1.2) (ctx := fun _ q => q.2.choose) hs' hr' (fun _ q => q.2.choose_spec.2) hz) fun κ x h1 => ?_
      have h2 := h1.choose_spec.1
      have h3 : cutsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e = _ := decCuts_eq h2
      have h4 : decA (B0 κ x) (K κ x) (s κ x) (p κ x) (ω κ x) c e = _ := decAt_eq h2 e
      rw [h3, h4]

/-- The cuts of the anchor are energies of the set. -/
theorem anchor_sub (h𝓔 : Energies u v 𝓔) (hs : StageNums l C u v H s B0 K σ ρ rc ri rn) (he : e ∈ Ioo u v)
    (hin : CutsBand l C u v 𝓔 fun κ x => inA (s κ x) (p κ x) c) (hn : ∀ κ ∈ C, ∀ᶠ x in l κ, e ∉ inA (s κ x) (p κ x) c) :
    CE C fun κ => ∀ᶠ x in l κ, (cutsA (B0 κ x) (s κ x) (p κ x) (ω κ x) c e : Set ℝ) ⊆ 𝓔 := by
  obtain ⟨B, hB, h⟩ := cell_ends h𝓔 hs.hu hs.hv hin he hn
  refine ⟨B, hB, fun κ hκ hκB => ?_⟩
  obtain ⟨q, hq, h1⟩ := h κ hκ hκB
  refine h1.mono fun x hx => ?_
  have hx1 := congrArg Prod.fst hx
  have hx2 := congrArg Prod.snd hx
  dsimp only at hx1 hx2
  unfold cutsA
  rcases decCtxs_cases (P κ x) (H κ x) (B0 κ x) (s κ x) (ph _ c) (ω κ x) (fun y => toSiteRec ((p κ x).2 e y)) (cellOf (inA (s κ x) (p κ x) c) e) with
    ⟨-, h2⟩ | ⟨-, ctx, h2, h3⟩
  · rw [decCuts_empty h2]; simp
  · rw [decCuts_eq h2]
    exact heatCuts_sub h𝓔.half (by rw [h3.lo_eq, hx1]; exact hq.1) (by rw [h3.hi_eq, hx2]; exact hq.2) _

/-- **`AnchorLaw` for the clearing data of the run.** -/
theorem anchorLaw (h𝓔 : Energies u v 𝓔) (hs : StageNums l C u v H s B0 K σ ρ rc ri rn)
    (hr : ∀ e ∈ 𝓔, e ∈ Ioo u v → ReadOK l C (ρ + ri + 1) c e p ω) (hin : CutsBand l C u v 𝓔 fun κ x => inA (s κ x) (p κ x) c)
    (hd : ∀ e ∈ 𝓔, e ∈ Ioo u v → ∀ κ ∈ C, ∀ᶠ x in l κ, e ∉ inA (s κ x) (p κ x) c → DecForm (B0 κ x) (s κ x) (p κ x) c e)
    {z : P3} (hz : z ∈ cube c (ρ + ri + 1)) :
    AnchorLaw l C u v 𝓔 (fun κ x => clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) ω (fun κ x => ph (H κ x).L) c z p where
  cuts e he h' := by
    have hsub : OwnMid l C u v (fun κ x => inC (clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) (p κ x) (ph (H κ x).L c)) e ⊆ C :=
      fun κ h => h.1
    have hn : ∀ κ ∈ OwnMid l C u v (fun κ x => inC (clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) (p κ x) (ph (H κ x).L c)) e,
        ∀ᶠ x in l κ, e ∉ inA (s κ x) (p κ x) c := fun κ hκ => hκ.2.mono fun x hx h1 => by
      have h2 := (mid_cell (F := bandF u v (inA (s κ x) (p κ x) c)) h'.1 h'.2.le).2.1
      exact h2 (by rw [show mid u v (bandF u v (inA (s κ x) (p κ x) c)) e = e from hx]; exact mem_bandF.2 ⟨h1, h'⟩)
    have h1 := anchor_stable h𝓔 (hs.mono hsub) ((hr e he h').mono hsub) h' (hin.mono hsub) hn
      (fun κ hκ => by filter_upwards [hd e he h' κ hκ.1, hn κ hκ] with x h1 h2 using h1 h2) hz
    exact cuts_of_stable (h1.map Prod.fst) (anchor_sub h𝓔 (hs.mono hsub) h' (hin.mono hsub) hn)
  flag e he h' := by
    have hsub : OwnMid l C u v (fun κ x => outC (clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) (ω κ x) (p κ x)
      (ph (H κ x).L c)) e ⊆ C := fun κ h => h.1
    have hn : ∀ κ ∈ OwnMid l C u v (fun κ x => outC (clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) (ω κ x) (p κ x)
        (ph (H κ x).L c)) e, ∀ᶠ x in l κ, e ∉ inA (s κ x) (p κ x) c := fun κ hκ => hκ.2.mono fun x hx h1 => by
      have h2 := (mid_cell (F := bandF u v (outC (clearLoc (P κ x) (H κ x) (PC κ x) (PV κ x) (B0 κ x) (K κ x) (s κ x)) (ω κ x) (p κ x)
        (ph (H κ x).L c))) h'.1 h'.2.le).2.1
      rw [hx] at h2
      exact h2 (mem_bandF.2 ⟨Finset.mem_union_left _ h1, h'⟩)
    exact (anchor_stable h𝓔 (hs.mono hsub) ((hr e he h').mono hsub) h' (hin.mono hsub) hn
      (fun κ hκ => by filter_upwards [hd e he h' κ hκ.1, hn κ hκ] with x h1 h2 using h1 h2) hz).map Prod.snd

end Decision

end Stage

end

end Anderson3D.PrefixClear
