import Anderson3D.GapCGeoMarks
import Anderson3D.GapCGeoNumerics

/-!
# Part C geometry: ordinary installation groups and flips from rooted installation

If the new terminals of a sweep are rooted (`RootedInstall`), then

* `RootedInstall.groups`: joining roots within `R = ⌊t^{-7u}⌋` gives components of at most `N B`
  roots, so the unions of `L∞`-balls of radius `(B+1) R_0` have at most `C t^{-3u}` sites and are
  separated by `t^{-6u}`. Here `N` bounds the number of tiles meeting an `R_alarm`-ball. It is not
  necessary to join at `t^{-χ}/(2C_B)`: the smaller radius suffices for the separation `t^{-6u}` used here.
* `RootedInstall.flip`: every new terminal has a flip-tail event within `C_u t^{-u}`.

On the run: `RunRooted` (per energy, any sweep) gives `RunOrdInstallGroups`
(`RunRooted.ordInstallGroups`) and `RunSweepInstallProvenance` (`RunRooted.installProvenance`).
`runRooted_of_sched` proves `RunRooted` for any run whose sweeps are rooted in the schedules;
`runRooted_of_exec` is the case of `GapA.Exec.execNext`.
-/

namespace Anderson3D.GapC.Geo

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.GapC
open AndersonTools

noncomputable section

/-! ## 1. Sparse centres give separated groups -/

/-- If every `L¹`-ball of radius `C R` around a centre holds at most `C` centres, the `L∞`-balls of
radius `r` around the centres are covered by groups of at most `C (2r+1)³` sites, at pairwise
distance at least `R + 1 - 6 r`. -/
theorem sparse_groups {L : ℕ} [NeZero L] (X : Finset (Torus3D L)) (C R r : ℕ)
    (hball : ∀ x ∈ X, (X.filter fun z => ResetGeom.torusL1Dist L x z ≤ C * R).card ≤ C) :
    ∃ G : Finset (Finset (Torus3D L)),
      (∀ x ∈ X, ∀ v, ResetGeom.torusLinfDist L x v ≤ r → ∃ B ∈ G, v ∈ B) ∧
      (∀ B ∈ G, B.card ≤ C * (2 * r + 1) ^ 3) ∧
      (∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ u ∈ B₁, ∀ w ∈ B₂,
        R + 1 ≤ ResetGeom.torusL1Dist L u w + 6 * r) := by
  classical
  let ball : Torus3D L → Finset (Torus3D L) := fun x =>
    Finset.univ.filter fun v => ResetGeom.torusLinfDist L x v ≤ r
  have hcomp : ∀ K ∈ StageTrans.pendComponents X R, K.card ≤ C := by
    intro K hK
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hK
    by_contra hlt
    push Not at hlt
    obtain ⟨Y, _, hYsub, hYcard, hYd⟩ := explore_pendComp X R hx C hlt
    have hYX : Y ⊆ X.filter fun z => ResetGeom.torusL1Dist L x z ≤ C * R := fun z hz =>
      Finset.mem_filter.mpr ⟨StageTrans.pendComp_subset X R x (hYsub hz), hYd z hz⟩
    have := (Finset.card_le_card hYX).trans (hball x hx)
    omega
  refine ⟨(StageTrans.pendComponents X R).image fun K => K.biUnion ball, ?_, ?_, ?_⟩
  · intro x hx v hv
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx),
      Finset.mem_biUnion.mpr ⟨x, StageTrans.mem_pendComp_self hx,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩⟩
  · intro B hB
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hB
    calc (K.biUnion ball).card ≤ K.card * (2 * r + 1) ^ 3 :=
          Finset.card_biUnion_le_card_mul _ _ _ fun x _ => OrdinaryTile.card_torusLinfBall_le L x r
      _ ≤ C * (2 * r + 1) ^ 3 := Nat.mul_le_mul_right _ (hcomp K hK)
  · intro B₁ h₁ B₂ h₂ hne u hu w hw
    obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨x, hx, hxu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨y, hy, hyw⟩ := Finset.mem_biUnion.mp hw
    have hsep := (StageTrans.pendComponents_pairwise_separated X R hK₁ hK₂
      (fun h => hne (by rw [h]))).1 x hx y hy
    have h1 := (torusL1Dist_le_three_mul_linf L x u).trans
      (Nat.mul_le_mul_left 3 (Finset.mem_filter.mp hxu).2)
    have h2 := (torusL1Dist_le_three_mul_linf L y w).trans
      (Nat.mul_le_mul_left 3 (Finset.mem_filter.mp hyw).2)
    have h3 := ResetGeom.torusL1Dist_triangle L x u y
    have h4 := ResetGeom.torusL1Dist_triangle L u w y
    rw [ResetGeom.torusL1Dist_comm L w y] at h4
    omega

/-- Union over tiles: if at most `N` tiles come within `ρ` of any point, sparse root sets with cap
`B` have at most `N B` roots in any `L¹`-ball of radius `S`, `2 S ≤ ρ`. -/
theorem union_ball_count {L : ℕ} [NeZero L] {n : ℕ} {Q : Fin n → Finset (Torus3D L)}
    {ρk Bk : Fin n → ℕ} {F : Fin n → Torus3D L → Prop} {X : Fin n → Finset (Torus3D L)}
    (hX : ∀ k, SparseRoots (Q k) (ρk k) (Bk k) (F k) (X k)) {ρ B N S : ℕ}
    (hρ : ∀ k, ρ ≤ ρk k) (hB : ∀ k, Bk k ≤ B) (hS : 2 * S ≤ ρ)
    (hover : ∀ x, ∃ A : Finset (Fin n), A.card ≤ N ∧
      ∀ k, (∃ y ∈ Q k, ResetGeom.torusLinfDist L x y ≤ ρ) → k ∈ A) (x : Torus3D L) :
    ∃ Z : Finset (Torus3D L), (∀ k, ∀ z ∈ X k, ResetGeom.torusL1Dist L x z ≤ S → z ∈ Z) ∧
      Z.card ≤ N * B := by
  classical
  obtain ⟨A, hA, hmem⟩ := hover x
  refine ⟨A.biUnion fun k => (X k).filter fun z => ResetGeom.torusL1Dist L x z ≤ S, ?_, ?_⟩
  · intro k z hz hd
    refine Finset.mem_biUnion.mpr ⟨k, hmem k ⟨z, (hX k).1 hz, ?_⟩, Finset.mem_filter.mpr ⟨hz, hd⟩⟩
    have := torusLinfDist_le_l1 L x z
    omega
  · refine (Finset.card_biUnion_le_card_mul _ _ B fun k _ => ?_).trans (Nat.mul_le_mul_right B hA)
    rcases ((X k).filter fun z => ResetGeom.torusL1Dist L x z ≤ S).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨c, hc⟩ := h
      obtain ⟨hcX, hcd⟩ := Finset.mem_filter.mp hc
      refine (Finset.card_le_card fun z hz => ?_).trans (((hX k).2.2 c hcX).trans (hB k))
      obtain ⟨hzX, hzd⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hzX, ?_⟩
      have h1 := torusLinfDist_le_l1 L c z
      have h2 := ResetGeom.torusL1Dist_triangle L c x z
      rw [ResetGeom.torusL1Dist_comm L c x] at h2
      have := hρ k
      omega

/-! ## 2. Stage scales -/

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Exploration radius `⌈t_s^{-u}⌉` (`TileConfig.R0`). -/
def stR0 (H : HorizonConfig P) (s : ℕ) : ℕ := Nat.ceil ((H.clock s) ^ (-Freedman.uPar))

/-- Alarm radius `⌈10 t_s^{-χ}⌉` (`TileConfig.Ralarm`). -/
def stRalarm (H : HorizonConfig P) (s : ℕ) : ℕ := Nat.ceil (10 * (H.clock s) ^ (-Freedman.chiPar))

/-- Tile geometry of one sweep: cascade cap at most `B`, installation radius at most `(B+1) R_0`,
alarm radius at least `R_alarm`, and at most `N` tiles within `R_alarm` of any point. -/
structure TileGeom (H : HorizonConfig P) (s B N : ℕ) {n : ℕ} (Q : Fin n → Finset (Torus3D H.L))
    (ρk Bk rk : Fin n → ℕ) : Prop where
  cap : ∀ k, Bk k ≤ B
  rad : ∀ k, rk k ≤ (B + 1) * stR0 H s
  alarm : ∀ k, stRalarm H s ≤ ρk k
  overlap : ∀ x, ∃ A : Finset (Fin n), A.card ≤ N ∧
    ∀ k, (∃ y ∈ Q k, ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s) → k ∈ A

/-- Smallness constant of the ordinary groups. -/
def swA (B N : ℕ) : ℝ := 12 * ((B : ℝ) + 1) + 1 + (N : ℝ) * B

/-- Clock threshold of the ordinary groups, depending on `B`, `N` only. -/
def swClock (B N : ℕ) : ℝ := (1 / swA B N) ^ (1 / Freedman.uPar)

/-- Size constant of the ordinary groups, depending on `B`, `N` only. -/
def swCord (B N : ℕ) : ℝ := (N : ℝ) * B * (4 * ((B : ℝ) + 1) + 1) ^ 3

lemma swA_ge_one (B N : ℕ) : 1 ≤ swA B N := by
  unfold swA
  have h1 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h2 : (0 : ℝ) ≤ (N : ℝ) * B := by positivity
  linarith

lemma swClock_pos (B N : ℕ) : 0 < swClock B N := by
  have := swA_ge_one B N
  unfold swClock
  positivity

lemma one_le_swCord {B N : ℕ} (hB : 1 ≤ B) (hN : 1 ≤ N) : 1 ≤ swCord B N := by
  unfold swCord
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (1 : ℝ) ≤ (4 * ((B : ℝ) + 1) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have h4 : (1 : ℝ) ≤ (N : ℝ) * B := by nlinarith
  nlinarith

lemma swA_le_clock {B N : ℕ} (hsmall : H.clock 0 ≤ swClock B N) (s : ℕ) :
    swA B N ≤ (H.clock s) ^ (-Freedman.uPar) := by
  have hA : 0 < swA B N := lt_of_lt_of_le one_pos (swA_ge_one B N)
  have h1 := clock_rpow_le_of_le_rpow H (one_div_pos.mpr hA) Freedman.uPar_pos hsmall
  have h2 := (clock_rpow_le_zero H Freedman.uPar_pos s).trans h1
  rw [Real.rpow_neg (H.clock_pos s).le]
  have h3 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (H.clock_pos s) _) h2
  rwa [one_div_one_div, one_div] at h3

lemma stR0_le (H : HorizonConfig P) (s : ℕ) :
    (stR0 H s : ℝ) ≤ 2 * (H.clock s) ^ (-Freedman.uPar) := by
  have h1 := one_le_clock_rpow_neg H Freedman.uPar_pos s
  have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg (H.clock_pos s).le (-Freedman.uPar))
  unfold stR0
  linarith

/-- **Ordinary installation groups from rooted installation**, in terms of the new clock `t_{s+1}`:
sizes `⌈swCord · t^{-3u}⌉`, separations `q^{6u} t^{-6u}`. -/
theorem RootedInstall.groups {s B N n : ℕ} {Q : Fin n → Finset (Torus3D H.L)}
    {ρk Bk rk : Fin n → ℕ} {F : Fin n → Torus3D H.L → Prop} (hT : TileGeom H s B N Q ρk Bk rk)
    (hsmall : H.clock 0 ≤ swClock B N) {T_in T_out : Finset (Torus3D H.L)}
    (hR : RootedInstall Q ρk Bk rk F T_in T_out) :
    ∃ G : Finset (Finset (Torus3D H.L)),
      (∀ v ∈ T_out, v ∉ T_in → ∃ D ∈ G, v ∈ D) ∧
      (∀ D ∈ G, D.card ≤ ceilM H (3 * Freedman.uPar) (swCord B N) (s + 1)) ∧
      (∀ D₁ ∈ G, ∀ D₂ ∈ G, D₁ ≠ D₂ → ∀ u ∈ D₁, ∀ w ∈ D₂,
        ordSep H (P.q ^ (6 * Freedman.uPar)) (s + 1) ≤ (ResetGeom.torusL1Dist H.L u w : ℝ)) := by
  classical
  obtain ⟨X, hX, hcov⟩ := hR
  have ht := H.clock_pos s
  have ht1 := H.clock_le_one s
  have hu := Freedman.uPar_pos
  set τ := (H.clock s) ^ (-Freedman.uPar) with hτ
  have hAτ : swA B N ≤ τ := swA_le_clock hsmall s
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hNB0 : (0 : ℝ) ≤ (N : ℝ) * B := by positivity
  have hτ1 : 1 ≤ τ := (swA_ge_one B N).trans hAτ
  have hNBτ : (N : ℝ) * B ≤ τ := by unfold swA at hAτ; linarith
  set p7 := (H.clock s) ^ (-(7 * Freedman.uPar)) with hp7
  set p6 := (H.clock s) ^ (-(6 * Freedman.uPar)) with hp6
  have h76 : p7 = τ * p6 := by
    rw [hp7, hp6, hτ, ← Real.rpow_add ht]; congr 1; ring
  have hp6τ : τ ≤ p6 := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hp60 : 0 < p6 := Real.rpow_pos_of_pos ht _
  have hp70 : 0 < p7 := Real.rpow_pos_of_pos ht _
  set R := Nat.floor p7 with hRdef
  have hRle : (R : ℝ) ≤ p7 := Nat.floor_le hp70.le
  have hR0 := stR0_le H s
  rw [← hτ] at hR0
  -- the join radius fits in the alarm radius
  have h2S : 2 * (N * B * R) ≤ stRalarm H s := by
    have h1 : (2 * (N * B * R) : ℝ) ≤ 10 * (H.clock s) ^ (-Freedman.chiPar) := by
      have h8 : τ * p7 = (H.clock s) ^ (-(8 * Freedman.uPar)) := by
        rw [hτ, hp7, ← Real.rpow_add ht]; congr 1; ring
      have h9 : (H.clock s) ^ (-(8 * Freedman.uPar)) ≤ (H.clock s) ^ (-Freedman.chiPar) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
          unfold Freedman.uPar Freedman.chiPar; norm_num)
      have h10 : (N : ℝ) * B * R ≤ τ * p7 :=
        mul_le_mul hNBτ hRle (Nat.cast_nonneg R) (by linarith)
      have h11 : 0 ≤ (H.clock s) ^ (-Freedman.chiPar) := Real.rpow_nonneg ht.le _
      linarith
    unfold stRalarm
    exact_mod_cast h1.trans (Nat.le_ceil _)
  set r := (B + 1) * stR0 H s with hr
  have hrle : (r : ℝ) ≤ 2 * ((B : ℝ) + 1) * τ := by
    rw [hr]; push_cast
    have := mul_le_mul_of_nonneg_left hR0 (by linarith : (0 : ℝ) ≤ (B : ℝ) + 1)
    linarith
  obtain ⟨G, hG1, hG2, hG3⟩ := sparse_groups (Finset.univ.biUnion X) (N * B) R r (by
    intro x _
    obtain ⟨Z, hZ, hZc⟩ := union_ball_count hX hT.alarm hT.cap h2S hT.overlap x
    refine (Finset.card_le_card fun z hz => ?_).trans hZc
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz1
    exact hZ k z hzk hz2)
  refine ⟨G, fun v hv hv0 => ?_, fun D hD => ?_, fun D₁ h₁ D₂ h₂ hne u hu' w hw => ?_⟩
  · obtain ⟨k, x, hx, hd⟩ := hcov v hv hv0
    exact hG1 x (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩) v (hd.trans (hT.rad k))
  · have h1 : ((N * B * (2 * r + 1) ^ 3 : ℕ) : ℝ) ≤
        swCord B N * (H.clock (s + 1)) ^ (-(3 * Freedman.uPar)) := by
      push_cast
      have h2 : 2 * (r : ℝ) + 1 ≤ (4 * ((B : ℝ) + 1) + 1) * τ := by nlinarith
      have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ ((4 * ((B : ℝ) + 1) + 1) * τ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
      have h4 : τ ^ 3 = (H.clock s) ^ (-(3 * Freedman.uPar)) := by
        rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
      have h5 : (H.clock s) ^ (-(3 * Freedman.uPar)) ≤
          (H.clock (s + 1)) ^ (-(3 * Freedman.uPar)) := by
        refine Real.rpow_le_rpow_of_nonpos (H.clock_pos (s + 1)) ?_ (by linarith)
        rw [H.clock_succ]
        exact mul_le_of_le_one_left ht.le P.hq_lt1.le
      have h6 : 0 ≤ (4 * ((B : ℝ) + 1) + 1) ^ 3 := by positivity
      calc (N : ℝ) * B * (2 * (r : ℝ) + 1) ^ 3
          ≤ (N : ℝ) * B * ((4 * ((B : ℝ) + 1) + 1) * τ) ^ 3 := mul_le_mul_of_nonneg_left h3 hNB0
        _ = swCord B N * τ ^ 3 := by unfold swCord; ring
        _ ≤ swCord B N * (H.clock (s + 1)) ^ (-(3 * Freedman.uPar)) := by
            rw [h4]
            exact mul_le_mul_of_nonneg_left h5 (by unfold swCord; positivity)
    unfold ceilM
    exact (hG2 D hD).trans (by exact_mod_cast h1.trans (Nat.le_ceil _))
  · have h1 : ((R : ℝ) + 1) ≤ (ResetGeom.torusL1Dist H.L u w : ℝ) + 6 * r := by
      exact_mod_cast hG3 D₁ h₁ D₂ h₂ hne u hu' w hw
    have h2 : p7 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ordSep H (P.q ^ (6 * Freedman.uPar)) (s + 1) = p6 := by
      unfold ordSep
      rw [H.clock_succ, Real.mul_rpow P.hq0.le ht.le, ← mul_assoc, ← Real.rpow_add P.hq0]
      simp [hp6]
    rw [h3]
    have h4 : (12 * ((B : ℝ) + 1) + 1) * p6 ≤ p7 := by
      rw [h76]
      refine mul_le_mul_of_nonneg_right ?_ hp60.le
      unfold swA at hAτ
      linarith
    have h5 : 12 * ((B : ℝ) + 1) * τ ≤ 12 * ((B : ℝ) + 1) * p6 :=
      mul_le_mul_of_nonneg_left hp6τ (by linarith)
    linarith

/-! ## 3. Flip form of the installation provenance -/

/-- A late root whose flip is revealed at stage `s` or later. -/
def LateFlip (H : HorizonConfig P) (s : ℕ) (η : (Torus3D H.L × Fin (H.m - 1)) → Bool)
    (x : Torus3D H.L) : Prop :=
  (H.clock s) ^ Freedman.aPar < H.lam ∧ ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ η (x, i) = true

/-- **(T1), per energy, from rooted installation**, for any flip constant `C_u ≥ 6 (B + 1)`. -/
theorem RootedInstall.flip {s B N n : ℕ} {Q : Fin n → Finset (Torus3D H.L)}
    {ρk Bk rk : Fin n → ℕ} {F : Fin n → Torus3D H.L → Prop} (hT : TileGeom H s B N Q ρk Bk rk)
    {η : (Torus3D H.L × Fin (H.m - 1)) → Bool} (hF : ∀ k x, F k x → LateFlip H s η x)
    {C_u : ℝ} (hCu : 6 * ((B : ℝ) + 1) ≤ C_u) {T_in T_out : Finset (Torus3D H.L)}
    (hR : RootedInstall Q ρk Bk rk F T_in T_out) {v : Torus3D H.L} (hv : v ∈ T_out)
    (hv0 : v ∉ T_in) :
    (H.clock (s + 1)) ^ Freedman.aPar < H.lam ∧
      η ∈ ordInstallFlipEvent H.L H.m (s + 1)
        (Nat.ceil (C_u * (H.clock (s + 1)) ^ (-Freedman.uPar))) v := by
  obtain ⟨X, hX, hcov⟩ := hR
  obtain ⟨k, x, hx, hd⟩ := hcov v hv hv0
  obtain ⟨hl, i, hi, hfi⟩ := hF k x ((hX k).2.1 x hx)
  have hle : H.clock (s + 1) ≤ H.clock s := by
    rw [H.clock_succ]
    exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le
  refine ⟨lt_of_le_of_lt (Real.rpow_le_rpow (H.clock_pos _).le hle
    (by unfold Freedman.aPar; norm_num)) hl, ?_⟩
  unfold ordInstallFlipEvent
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, ?_⟩
  · have h1 : ResetGeom.torusL1Dist H.L v x ≤ 3 * ((B + 1) * stR0 H s) := by
      refine (torusL1Dist_le_three_mul_linf H.L v x).trans (Nat.mul_le_mul_left 3 ?_)
      rw [torusLinfDist_comm]
      exact hd.trans (hT.rad k)
    have h2 : ((3 * ((B + 1) * stR0 H s) : ℕ) : ℝ) ≤
        C_u * (H.clock (s + 1)) ^ (-Freedman.uPar) := by
      push_cast
      have h3 := stR0_le H s
      have h4 : (H.clock s) ^ (-Freedman.uPar) ≤ (H.clock (s + 1)) ^ (-Freedman.uPar) :=
        Real.rpow_le_rpow_of_nonpos (H.clock_pos (s + 1)) hle
          (by have := Freedman.uPar_pos; linarith)
      have h5 : (0 : ℝ) ≤ (B : ℝ) + 1 := by positivity
      have h6 : 0 ≤ (H.clock (s + 1)) ^ (-Freedman.uPar) := Real.rpow_nonneg (H.clock_pos _).le _
      calc 3 * (((B : ℝ) + 1) * (stR0 H s : ℝ))
          ≤ 3 * (((B : ℝ) + 1) * (2 * (H.clock (s + 1)) ^ (-Freedman.uPar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h5) (by norm_num)
        _ = 6 * ((B : ℝ) + 1) * (H.clock (s + 1)) ^ (-Freedman.uPar) := by ring
        _ ≤ C_u * (H.clock (s + 1)) ^ (-Freedman.uPar) := mul_le_mul_of_nonneg_right hCu h6
    exact h1.trans (by exact_mod_cast h2.trans (Nat.le_ceil _))
  · unfold StageState.siteFlipTailEvent
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, hfi⟩

/-! ## 4. On the run -/

/-- **The run's sweeps are rooted** at every open energy: any sweep whose installations come from
late cascades with the spatial count alarm. -/
def RunRooted (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (B N : ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    ∃ (n : ℕ) (Q : Fin n → Finset (Torus3D H.L)) (ρk Bk rk : Fin n → ℕ)
      (F : Fin n → Torus3D H.L → Prop), TileGeom H k B N Q ρk Bk rk ∧
      (∀ j x, F j x → LateFlip H k (fullOmegaFlips ω) x) ∧
      RootedInstall Q ρk Bk rk F
        ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet
        ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet

variable {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}

/-- **`RunOrdInstallGroups` from a rooted run.** -/
theorem RunRooted.ordInstallGroups {B N : ℕ} (hR : RunRooted P H S0 I B N)
    (hsmall : H.clock 0 ≤ swClock B N) :
    RunOrdInstallGroups P H S0 I (ceilM H (3 * Freedman.uPar) (swCord B N))
      (ordSep H (P.q ^ (6 * Freedman.uPar))) := by
  classical
  intro ω k hk E
  by_cases hE : E ∈ Set.Ioo P.u P.v ∧ E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ)
  · obtain ⟨n, Q, ρk, Bk, rk, F, hT, _, hroot⟩ := hR ω k hk E hE.1 hE.2
    obtain ⟨G, h1, h2, h3⟩ := hroot.groups hT hsmall
    exact ⟨G, fun _ _ => ⟨h1, h2, h3⟩⟩
  · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hE⟩

/-- **`RunSweepInstallProvenance` (T1) from a rooted run.** -/
theorem RunRooted.installProvenance {B N : ℕ} (hR : RunRooted P H S0 I B N)
    (hCu : 6 * ((B : ℝ) + 1) ≤ I.sw.C_u) : RunSweepInstallProvenance P H S0 I := by
  intro ω k hk E v hE hnc hv hv0
  obtain ⟨n, Q, ρk, Bk, rk, F, hT, hF, hroot⟩ := hR ω k hk E hE hnc
  exact hroot.flip hT hF hCu hv hv0

/-! ## 5. Any sweep over a family of schedules -/

/-- Schedules for all stages, reading the full sample. -/
abbrev RunSched (P : ScaleParams) (H : HorizonConfig P) (I : RepairedStageReplayInputs P H) : Type :=
  (s : Fin H.m) → GapA.Exec.SweepSchedule P H (FullOmega H.L H.m I.PrivCoord I.PrivVal) s.val

/-- Uniform geometry of the schedules (properties of the tiling only): each tile is processed at
most once, cascade caps are at most `B`, and at most `N` tiles come within `R_alarm` of any point. -/
structure SchedTileGeom (sched : RunSched P H I) (B N : ℕ) : Prop where
  nodup : ∀ s, (sched s).order.Nodup
  cap : ∀ s k, ((sched s).cfg k).B_cap ≤ B
  overlap : ∀ (s : Fin H.m) (x : Torus3D H.L), ∃ A : Finset (Fin (sched s).nT), A.card ≤ N ∧
    ∀ k, (∃ y ∈ ((sched s).cfg k).Q_tile,
      ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s.val) → k ∈ A

/-- The tile seeds read true flips of the sample, from stage `s` on. -/
def SeedReadsFlips (sched : RunSched P H I) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) k x, 1 ≤ s.val →
    OrdinaryTile.omegaNextFlip ((sched s).cfg k) ((sched s).seed k ω) x = true →
    ∃ i : Fin (H.m - 1), s.val ≤ i.val + 1 ∧ fullOmegaFlips ω (x, i) = true

/-- **The run's sweeps are rooted in the schedules** at every open energy. -/
def RunSchedRooted (S0 : Stage0StartData P H) (sched : RunSched P H I) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    SchedRooted (sched ⟨k, Nat.lt_of_succ_le hk⟩) ω
      ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet
      ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet

/-- The run's sweep output has, at open energies, the terminals of the map `out` applied to the
entering family. -/
def RunSweepTerminals (S0 : Stage0StartData P H)
    (out : FullOmega H.L H.m I.PrivCoord I.PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
      GlobalStageState H.L) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet =
      (out ω ⟨k, Nat.lt_of_succ_le hk⟩
        (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet

lemma schedGeom_of {sched : RunSched P H I} {B N : ℕ} (hG : SchedTileGeom sched B N)
    (s : Fin H.m) :
    TileGeom H s.val B N (fun k => ((sched s).cfg k).Q_tile)
      (fun k => ((sched s).cfg k).Ralarm) (fun k => ((sched s).cfg k).B_cap)
      (fun k => (((sched s).cfg k).B_cap + 1) * ((sched s).cfg k).R0) :=
  ⟨fun j => hG.cap s j, fun j => Nat.mul_le_mul_right _ (Nat.succ_le_succ (hG.cap s j)),
    fun _ => le_rfl, hG.overlap s⟩

/-- A tile root is a late flip, if the tile seed reads true flips. -/
lemma lateFlip_of_tileRoot {s l : ℕ} {T : OrdinaryTile.TileConfig P H s l}
    {ωT : OrdinaryTile.TileOmega P H T} {η : (Torus3D H.L × Fin (H.m - 1)) → Bool}
    {x : Torus3D H.L} (hx : TileRoot T ωT x)
    (hseed : 1 ≤ s → OrdinaryTile.omegaNextFlip T ωT x = true →
      ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ η (x, i) = true) : LateFlip H s η x := by
  obtain ⟨_, hlate, hs1, hflip⟩ := hx
  refine ⟨?_, hseed hs1 hflip⟩
  unfold OrdinaryTile.TileConfig.isLate OrdinaryTile.TileConfig.t at hlate
  exact of_decide_eq_true hlate

/-- **A run whose sweeps are rooted in the schedules is rooted.** Independent of the sweep's
definition. The per-state statements are `rootedInstall_sweepEnd` for `GapAExec.lean` and
`rootedInstall_sweepEndM` (`GapCGeoMass.lean`) for the mass-aware sweep. -/
theorem runRooted_of_sched {sched : RunSched P H I} {B N : ℕ} (hG : SchedTileGeom sched B N)
    (hseed : SeedReadsFlips sched) (hrun : RunSchedRooted S0 sched) : RunRooted P H S0 I B N := by
  intro ω k hk E hE hnc
  have hroot := hrun ω k hk E hE hnc
  have hgeom := schedGeom_of hG ⟨k, Nat.lt_of_succ_le hk⟩
  have hflip : ∀ j x, TileRoot ((sched ⟨k, Nat.lt_of_succ_le hk⟩).cfg j)
      ((sched ⟨k, Nat.lt_of_succ_le hk⟩).seed j ω) x →
      LateFlip H k (fullOmegaFlips ω) x := fun j x hx =>
    lateFlip_of_tileRoot hx (hseed ω ⟨k, Nat.lt_of_succ_le hk⟩ j x)
  exact ⟨_, _, _, _, _, _, hgeom, hflip, hroot⟩

/-- **The execution of `GapAExec.lean` is rooted.** -/
theorem runRooted_of_exec {D : GapA.Exec.ExecData P H I.PrivCoord I.PrivVal} {B N : ℕ}
    (hG : SchedTileGeom D.sched B N) (hseed : SeedReadsFlips D.sched)
    (hrun : RunSweepTerminals S0 fun ω s st => GapA.Exec.execNext D ω s st) :
    RunRooted P H S0 I B N := by
  refine runRooted_of_sched hG hseed fun ω k hk E hE hnc => ?_
  rw [hrun ω k hk E hE hnc, GapA.Exec.execNext_terminalSet]
  exact rootedInstall_sweepEnd (D.sched ⟨k, Nat.lt_of_succ_le hk⟩) ω _ (hG.nodup _)

end

end Anderson3D.GapC.Geo
