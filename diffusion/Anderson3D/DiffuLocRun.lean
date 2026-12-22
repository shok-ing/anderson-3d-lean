import Anderson3D.DiffuLocMark
import Anderson3D.DiffuPrefixRun

/-!
# The environments of the run are close to local functions of the stored run

`stRecs S n ω j` : the stored records after `j` stages, as functions of the energy; they are what the stored run `runPair` computes.

* `runS_rec` : on good energies the state of the run has these records.
* `locX` : the environment computed from the stored records of the stages from `j₀` on by `locEnv`, with radii `R s` and depths `Q s`.
  It is defined for all samples and energies.
* **`exists_locX`** : for a continuous function of finitely many coordinates there are `R`, `Q` such that its values at the exact
  environments and at `locX` differ by at most `ε`, for almost all horizons, all samples, all sites and all good energies.
* `StageTame` : for these radii and depths the damping has a positive lower bound along all iterates of the stored reset, the lengths `ℓ`
  are at least `1/4`, and the metric condition holds with one number; so the box inverses of all levels are bounded.
* `envY_run_of_loc` : so the limit law `EnvRun` follows, at every energy which is good for all horizons, if the functions of `locX`
  are local fields; `ae_good` : almost every energy of the band is good for all horizons.

## Range of the approximation

The approximation is uniform in the horizon for each FIXED stage only: `R s` and `Q s` depend on the stage `s` (they grow when the
clock tends to zero), and the horizons for which it holds depend on the set `I` of coordinates. It holds
* from a first stage `j₀` with `σ² q*^j₀ ≤ t₀` on, where `t₀` depends on the band only. Nothing is said about the finitely many earlier
  stages, where the clock is not small;
* at good energies only. Near an exceptional energy of a horizon nothing is lost and nothing is claimed, since the exceptional set of
  every horizon is finite and the statement is for a fixed energy; there is no uniformity needed in the distance to the exceptional set.
-/

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open Anderson3D.PrefixTree Anderson3D.DiffuEx Anderson3D.GapLoc
open AndersonTools

noncomputable section

section LocRun

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
variable (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- Stored records after `j` stages, from the stored run. -/
def stRecs (n : ℕ) (ω : (S.z n).Om) (j : ℕ) (E : ℝ) : Torus3D (S.z n).H.L → SRec :=
  (runPair (RL3 (S.z n) (stdT (S.c n).k (S.c n).D (S.z n))) (S.z n).P.u (S.z n).P.v ω j).2 E

/-- **On good energies the state of the run has the stored records**, and the energy `E`. -/
theorem runS_rec {n j : ℕ} (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) {E : ℝ} (hE : E ∈ goodE S n) :
    (runS S n ω j E).E = E ∧ ∀ i, eraseExact ((runS S n ω j E).site i) = eraseExact (stRecs S n ω j E i).site := by
  rw [runS_eq S hj]
  have hc := excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n)) (by exact_mod_cast hE.2) ω j hj
  have h := (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω j hj).buf
  exact ⟨h.1.2.energy E hE.1 hc, h.2.rest.1.1 E hE.1 hc⟩

variable (j₀ : ℕ) (K : Coup S)

/-- **The environment computed from the stored records** of the stages from `j₀` on. -/
def locX (bd : ℕ → Site3D → ℝ) (R Q : ℕ → ℕ) (n : ℕ) (ω : K.Ω) (E : ℝ) (x : Torus3D (side S n)) : EnvSp (envC S) bd :=
  locEnv (envC S) bd (fun s => recEnv ((S.z n).H.clock (j₀ + s)) E (stRecs S n (K.π n ω) (j₀ + s) E)) R Q x

include S in
lemma qs_bounds : 0 < qs ∧ qs ≤ β :=
  ⟨by linarith [ge_of_tendsto' S.q_lim fun n => (S.c n).k.hq_lo.le], le_of_tendsto' S.q_lim fun n => (S.q_lt n).le⟩

/-- **Bounds along the iterates**, for almost all horizons, all samples, all good energies and all sites, at the stage `j`. -/
def StageTame (j R Q : ℕ) : Prop := 1 ≤ R ∧ ∃ c > 0, ∃ bm : ℝ, ∀ᶠ n in atTop, j ≤ (S.z n).H.m ∧ ∀ (ω : (S.z n).Om), ∀ E ∈ goodE S n,
  ∀ st : GlobalStageState (S.z n).H.L, st = recEnv ((S.z n).H.clock j) E (stRecs S n ω j E) →
    (∀ x z, (ResetGeom.torusL1Dist (S.z n).H.L x z : ℝ) / 2 - bm ≤ ResetGeom.collapsedDist (S.z n).H.L st.terminalSet x z) ∧
    (∀ y ∈ st.activeSet, 1 / 4 ≤ (st.site y).ℓ) ∧ ∀ k ≤ Q, ∀ y ∈ st.activeSet, c ≤ st.t * (locR st R k y).im

/-- The local field reads the stored records only. -/
lemma locR_rec {L : ℕ} [NeZero L] {G G' : GlobalStageState L} (ht : G.t = G'.t) (hE : G.E = G'.E)
    (h : ∀ i, eraseExact (G.site i) = eraseExact (G'.site i)) (hL : 3 ≤ L) (R k : ℕ) (x : Torus3D L) : locR G R k x = locR G' R k x :=
  locR_congr hL (S := bare G) (S' := bare G') ht hE R k x fun v _ => h v

/-- **One stage**: the local marks are uniformly close to the exact ones, with bounds along the iterates. -/
theorem exists_locMark (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ∃ t₀ > 0, ∀ {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
    (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M), β < 1 → ∀ j : ℕ, σ ^ 2 * qs ^ j ≤ t₀ → ∀ ε > 0, ∃ R Q : ℕ,
      StageTame S j R Q ∧ ∀ᶠ n in atTop, j ≤ (S.z n).H.m ∧ ∀ (ω : (S.z n).Om), ∀ E ∈ goodE S n, ∀ x i,
        ‖locMark (recEnv ((S.z n).H.clock j) E (stRecs S n ω j E)) R Q x i -
          EnvSp.raw (recOf (runS S n ω j E)) (recW (runS S n ω j E)) (recV (runS S n ω j E)) x i‖ ≤ ε := by
  obtain ⟨t₀, c, h0, hc, H⟩ := exists_loc_run ha hab hb
  refine ⟨t₀, h0, fun {D N β qs σ t₁ kf M} S hβ j hj ε hε => ?_⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = max 1 (2 * P₀.M_aux + 2 * (P₀.C_r + 1)) := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨R₀, Q, h⟩ := H S hβ (sig_pos S) j hj (min 1 (ε / B)) (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = max R₀ 1 := ⟨_, rfl⟩
  obtain ⟨K', h⟩ := h R (hR ▸ le_max_left _ _)
  have hT := S.clock_lim_pos (sig_pos S) j
  have hlim := S.clock_lim hβ j
  generalize σ ^ 2 * qs ^ j = T at hT hlim
  refine ⟨R, Q, ⟨hR ▸ le_max_right _ _, T / 2 * c, by positivity, P₀.C_met * (T / 2) ^ (-(103 / 100 : ℝ)), ?_⟩, ?_⟩
  · filter_upwards [h, S.m_lim.eventually_ge_atTop j, hlim.eventually_const_le (show T / 2 < T by linarith)] with n h1 h2 h3
    refine ⟨h2, fun ω E hE st hst => ?_⟩
    obtain ⟨f1, f2⟩ := runS_finSt S h2 ω
    obtain ⟨-, g1⟩ := h1 h2 ω E (f2 E hE).1 (f2 E hE).2
    rw [f1] at g1
    obtain ⟨-, hl⟩ := runS_legal S h2 ω hE
    have ht := runS_t S h2 ω hE
    obtain ⟨hEE, hrec⟩ := runS_rec S h2 ω hE
    have hL : 3 ≤ (S.z n).H.L := by have := (S.z n).H.hL_ge8; omega
    have e7 : (S.z n).P.C_met = P₀.C_met := by rw [hP₀]; rfl
    generalize runS S n ω j E = G at g1 hl ht hEE hrec
    have hst1 : st.t = G.t := by rw [hst, ht]; rfl
    have hst2 : st.E = G.E := by rw [hst, hEE]; rfl
    have hsite : ∀ i, eraseExact (st.site i) = eraseExact (G.site i) := fun i => by rw [hst]; exact (hrec i).symm
    have hkind : ∀ i, (st.site i).kind = (G.site i).kind := fun i => (congrArg SiteData.kind (hsite i) :)
    have hA : ∀ i, i ∈ st.activeSet → i ∈ G.activeSet := fun i hi =>
      GapLoc.mem_active_iff.2 (hkind i ▸ GapLoc.mem_active_iff.1 hi)
    have hTm : st.terminalSet = G.terminalSet := by
      unfold GlobalStageState.terminalSet
      exact Finset.filter_congr fun i _ => by rw [hkind i]
    have ht3 : T / 2 ≤ G.t := ht ▸ h3
    refine ⟨fun x z => ?_, fun y hy => ?_, fun k hk y hy => ?_⟩
    · rw [hTm]
      refine le_trans ?_ (hl.collapsed_metric x z)
      have h4 : G.t ^ (-(103 / 100 : ℝ)) ≤ (T / 2) ^ (-(103 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ht3 (by norm_num)
      rw [e7]
      linarith [mul_le_mul_of_nonneg_left h4 P₀.hCmet_pos.le]
    · have h4 : (st.site y).ℓ = (G.site y).ℓ := (congrArg SiteData.ℓ (hsite y) :)
      rw [h4]
      exact (g1.ell y (hA y hy)).1
    · rw [hst1, locR_rec hst1 hst2 hsite hL]
      exact mul_le_mul ht3 (g1.im k hk y (hA y hy)) hc.le (ht ▸ (S.z n).H.clock_pos j).le
  · filter_upwards [h, S.m_lim.eventually_ge_atTop j] with n h1 h2
    refine ⟨h2, fun ω E hE x i => ?_⟩
    obtain ⟨f1, f2⟩ := runS_finSt S h2 ω
    obtain ⟨g1, -⟩ := h1 h2 ω E (f2 E hE).1 (f2 E hE).2
    rw [f1] at g1
    obtain ⟨hst, hl⟩ := runS_legal S h2 ω hE
    have ht := runS_t S h2 ω hE
    obtain ⟨hEE, hrec⟩ := runS_rec S h2 ω hE
    have hL : 3 ≤ (S.z n).H.L := by have := (S.z n).H.hL_ge8; omega
    have e4 : (S.z n).P.M_aux = P₀.M_aux := by rw [hP₀]; rfl
    have e5 : (S.z n).P.C_r = P₀.C_r := by rw [hP₀]; rfl
    have hco := GapCCore.resetCoords_of_legal hl
    rw [e4, e5] at hco
    generalize runS S n ω j E = G at g1 hl ht hEE hrec hco ⊢
    rw [locMark_rec (S' := G) ht.symm hEE.symm (fun i => (hrec i).symm) hL]
    have hε1 : min 1 (ε / B) ≤ 1 := min_le_left _ _
    have key := locMark_near g1 (ht ▸ (S.z n).H.clock_pos j) (ht ▸ (S.z n).H.clock_le_one j) (by positivity) hco.ha_hi
      (C := P₀.C_r + 1) (fun x hx => (hco.hr_hi x hx).trans (by linarith)) (fun x hx => by
        have h3 := norm_add_le (G.site x).rExact (locR G R Q x - (G.site x).rExact)
        rw [add_sub_cancel] at h3
        exact h3.trans (add_le_add (hco.hr_hi x hx) ((g1.field x hx).trans hε1))) x i
    refine key.trans ?_
    rw [← hB]
    calc B * min 1 (ε / B) ≤ B * (ε / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le
      _ = ε := mul_div_cancel₀ _ hB0.ne'

/-- **The exact environments are close to the local ones**, seen through a continuous function of finitely many
coordinates, with radii and depths for which there are bounds along the iterates at every stage.  See the head of the file for what is
uniform. -/
theorem exists_locX (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ∃ t₀ > 0, ∀ {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
    (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M), β < 1 → ∀ j₀ : ℕ, σ ^ 2 * qs ^ j₀ ≤ t₀ →
    ∀ bd, RowBound S j₀ bd → ∀ K : Coup S, ∀ (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)), ∀ ε > 0,
      ∃ R Q : ℕ → ℕ, (∀ s, StageTame S (j₀ + s) (R s) (Q s)) ∧ ∀ᶠ n in atTop, ∀ (ω : K.Ω), ∀ E ∈ goodE S n, ∀ x,
        |G (EnvSp.keep I ((envY S j₀ bd K).X n ω E x)) - G (EnvSp.keep I (locX S j₀ K bd R Q n ω E x))| ≤ ε := by
  obtain ⟨t₀, h0, H⟩ := exists_locMark ha hab hb
  refine ⟨t₀, h0, fun {D N β qs σ t₁ kf M} S hβ j₀ hj bd hbd K G I ε hε => ?_⟩
  obtain ⟨δ, hδ, hG⟩ := EnvSp.exists_unif G I hε
  have hq := qs_bounds S
  have hσ := sig_pos S
  choose R Q hT hRQ using fun s : ℕ => H S hβ (j₀ + s) (by
    rw [pow_add, ← mul_assoc]
    exact (mul_le_of_le_one_right (by have := hq.1; positivity) (pow_le_one₀ hq.1.le (hq.2.trans hβ.le))).trans hj) (δ / 2) (half_pos hδ)
  refine ⟨R, Q, hT, ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ s ∈ I.image fun q => q.2.1, _ :=
    (Finset.eventually_all _).2 fun s _ => (hRQ s).and (hbd.inRange K s)
  filter_upwards [h1] with n hn ω E hE x
  refine hG _ _ fun q hq => ?_
  obtain ⟨⟨-, h2⟩, h3⟩ := hn q.2.1 (Finset.mem_image_of_mem _ hq)
  have h4 := (h3 (ω, E) hE).raw_le (b := bd) (r := envR S j₀ K n (ω, E)) (W := envW S j₀ K n (ω, E)) (V := envV S j₀ K n (ω, E))
    (x + projTorus (side S n) q.1) q.2.2
  have h5 := h2 (K.π n ω) E hE (x + projTorus (side S n) q.1) q.2.2
  have e1 : envR S j₀ K n (ω, E) q.2.1 = recOf (runS S n (K.π n ω) (j₀ + q.2.1) E) := recOn_of_mem hE
  have e2 : envW S j₀ K n (ω, E) q.2.1 = recW (runS S n (K.π n ω) (j₀ + q.2.1) E) := funext fun x => indicator_of_mem hE _
  have e3 : envV S j₀ K n (ω, E) q.2.1 = recV (runS S n (K.π n ω) (j₀ + q.2.1) E) := funext fun x => indicator_of_mem hE _
  have hr := markRad_nonneg (envC S) bd q.2.1 q.2.2
  change ‖(EnvSp.cut hr (EnvSp.raw (envR S j₀ K n (ω, E) q.2.1) (envW S j₀ K n (ω, E) q.2.1) (envV S j₀ K n (ω, E) q.2.1)
      (x + projTorus (side S n) q.1) q.2.2) : ℂ) -
    (EnvSp.clamp hr (locMark (recEnv ((S.z n).H.clock (j₀ + q.2.1)) E (stRecs S n (K.π n ω) (j₀ + q.2.1) E)) (R q.2.1) (Q q.2.1)
      (x + projTorus (side S n) q.1) q.2.2) : ℂ)‖ ≤ δ
  rw [EnvSp.cut_of _ h4, norm_sub_rev]
  refine (EnvSp.clamp_near _ h4).trans ?_
  rw [e1, e2, e3]
  linarith

/-- Almost every energy of the band is good for all horizons. -/
lemma ae_good : ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))), ∀ n, E ∈ goodE S n :=
  ae_all_iff.2 fun n => ae_iff.2 (goodE_compl (S := S) n)

variable {S j₀} in
/-- **`EnvRun` from the local functions of the stored run.**  At an energy which is good for all horizons it suffices that the
functions `G ∘ keep I` of `locX`, with radii and depths for which `StageTame` holds, are local fields. -/
theorem envY_run_of_loc {bd : ℕ → Site3D → ℝ} {K : Coup S} {E : ℝ} (hE : ∀ n, E ∈ goodE S n)
    (hclose : ∀ (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)), ∀ ε > 0, ∃ R Q : ℕ → ℕ,
      (∀ s, StageTame S (j₀ + s) (R s) (Q s)) ∧ ∀ᶠ n in atTop,
      ∀ (ω : K.Ω), ∀ E ∈ goodE S n, ∀ x,
        |G (EnvSp.keep I ((envY S j₀ bd K).X n ω E x)) - G (EnvSp.keep I (locX S j₀ K bd R Q n ω E x))| ≤ ε)
    (h : ∀ (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)) (R Q : ℕ → ℕ),
      (∀ s, StageTame S (j₀ + s) (R s) (Q s)) → ∃ B c : ℝ,
      LocalField atTop K.P (side S) (fun n ω x => G (EnvSp.keep I (locX S j₀ K bd R Q n ω E x))) B c) :
    EnvRun atTop K.P (side S) fun n ω x => (envY S j₀ bd K).X n ω E x := by
  refine envY_run S fun G I ε hε => ?_
  obtain ⟨R, Q, hT, h1⟩ := hclose G I ε hε
  obtain ⟨B, c, h2⟩ := h G I R Q hT
  refine ⟨_, B, c, h2, ?_⟩
  filter_upwards [h1] with n hn
  have h3 : ∀ ω, avg (side S n) (fun x => |G (EnvSp.keep I ((envY S j₀ bd K).X n ω E x)) -
      G (EnvSp.keep I (locX S j₀ K bd R Q n ω E x))|) ≤ ε := fun ω => by
    have hL : (0 : ℝ) < (side S n : ℝ) ^ 3 := by
      have : (0 : ℝ) < side S n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
      positivity
    unfold avg
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ ε fun x _ => hn ω E (hE n) x) (inv_nonneg.2 hL.le)).trans_eq ?_
    rw [Finset.card_univ, card_torus3D, nsmul_eq_mul]; push_cast
    rw [inv_mul_cancel_left₀ hL.ne']
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (integrable_const ε) (ae_of_all _ h3)).trans_eq ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => abs_nonneg _)
  · rw [integral_const, probReal_univ, one_smul]

end LocRun

end

end Anderson3D.BdryRun
