import Anderson3D.GapAExec2Loc
import Anderson3D.GapLocEnt

/-!
# Part A: the tile cuts of the stored run

The cuts of a tile are the level cuts of the box inverse of the
stored entering state, for the first trial and for the retry.

* `boxCuts_card_le`: at most `4 |Q|³ (2 K + 1)` cuts, without hypothesis on the operator.
* `entCuts`: `boxCuts` on the trimmed box of the entering state `locInit` at its stored diagonal, for the
  active sites.  `entCuts_congr`: it reads the box only.
* `schedTsub`: the cuts `tsub` of `StoredData`; `Kg s`, `δg s` are the grid parameters of the levels.
* `schedTsub_local`: the locality clause of `StoredDataOK`.
* `schedTsub_card`, `log_cuts_le`, `schedTsub_log`: the number of cuts, and `log (M + 1) ≤ C (1 + z)`
  with `C` depending on `B` and on the exponents of the grid only.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-- **Number of level cuts of a box inverse.** -/
theorem boxCuts_card_le {L : ℕ} [NeZero L] (Q A : Finset (Torus3D L)) (y : Torus3D L → ℂ) (K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : (boxCuts Q A y K δ).card ≤ 4 * Q.card ^ 3 * (2 * K + 1) := by
  classical
  have hv : ∀ E : ℝ, E ∉ Icc (1 : ℝ) 0 := fun E h => absurd (h.1.trans h.2) (by norm_num)
  have h := (ResetGeom.resolvent_opNorm_oscillation_le (ResetGeom.cutSchrodingerMat L Q y 0)
    (Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A) K (a := 1) (b := 0) hδ
    (fun E hE => absurd hE (hv E)) (fun E hE => absurd hE (hv E)) fun E hE => absurd hE (hv E)).1
  refine h.trans ?_
  rw [Fintype.card_coe]
  calc _ ≤ 4 * Q.card ^ 2 * (2 * K + 1) * Q.card := by
        gcongr
        exact card_filter_sub Q A
    _ = _ := by ring

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Cuts of one trial**: level cuts of the box inverse of the stored entering state. -/
def entCuts {s l : ℕ} (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (rec : Torus3D H.L → SiteData)
    (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) (K : ℕ) (δ : ℝ) : Finset ℝ :=
  let ini := locInit T B 0 rec mass sgn
  boxCuts (trimBox B ini.curSt) ini.curSt.activeSet (mixedDiag T.t ini.curSt ini.portMass) K δ

lemma entCuts_congr {s l : ℕ} (T : TileConfig P H s l) (B : Finset (Torus3D H.L))
    {rec rec' : Torus3D H.L → SiteData} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    (h : ∀ i ∈ B, rec i = rec' i) (hm : ∀ i ∈ B, m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) (K : ℕ) (δ : ℝ) :
    entCuts T B rec m σ K δ = entCuts T B rec' m' σ' K δ := by
  unfold entCuts; rw [locInit_congr T B 0 h hm hσ]

lemma entCuts_card {s l : ℕ} (T : TileConfig P H s l) (B : Finset (Torus3D H.L))
    (rec : Torus3D H.L → SiteData) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (K : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : (entCuts T B rec m σ K δ).card ≤ 4 * B.card ^ 3 * (2 * K + 1) := by
  refine (boxCuts_card_le _ _ _ K hδ).trans ?_
  gcongr
  exact trimBox_sub _ _

/-! ## The concrete schedule -/

variable {I : SchedInp P H}

/-- **The tile cuts of the concrete schedule**: those of the first trial and those of the retry. -/
def schedTsub (I : SchedInp P H) (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ) :
    ∀ s : Fin H.m, Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ := fun s k r _ =>
  entCuts (I.cfg s k false) (schedBox I s k) (fun i => (r i).site) (fun i => (r i).mass)
      (fun i => decide (0 < (r i).site.a)) (Kg s) (δg s) ∪
    entCuts (I.cfg s k true) (schedBox I s k) (rejectRec (I.cfg s k false).Q_test fun i => (r i).site)
      (fun i => (r i).mass) (fun i => decide (0 < (r i).site.a)) (Kg s) (δg s)

/-- **Locality of the tile cuts**: they read the box only. -/
theorem schedTsub_local (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ) (s : Fin H.m) (k : Fin (I.grid s).nT)
    (r r' : Torus3D H.L → SRec) (h : ∀ y ∈ schedBox I s k, r y = r' y) :
    schedTsub I Kg δg s k r = schedTsub I Kg δg s k r' := by
  have h1 : ∀ i ∈ schedBox I s k, (r i).site = (r' i).site := fun i hi => by rw [h i hi]
  have h2 : ∀ i ∈ schedBox I s k, (r i).mass = (r' i).mass := fun i hi => by rw [h i hi]
  have h3 : ∀ i ∈ schedBox I s k, decide (0 < (r i).site.a) = decide (0 < (r' i).site.a) :=
    fun i hi => by rw [h i hi]
  funext K
  unfold schedTsub
  rw [entCuts_congr _ _ h1 h2 h3, entCuts_congr _ _ (rejectRec_congr h1) h2 h3]

/-- **`StoredDataOK`** for the tile cuts `schedTsub` and two local stored resets. -/
theorem storedDataOK_of_resets (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ)
    {R1 R2 : Fin H.m → ResetLoc (Torus3D H.L)} (h1 : ∀ s, ResetLocOK (R1 s)) (h2 : ∀ s, ResetLocOK (R2 s)) :
    StoredDataOK (I := I) ⟨schedTsub I Kg δg, R1, R2⟩ :=
  ⟨schedTsub_local Kg δg, h1, h2⟩

/-! ## The number of cuts -/

theorem schedTsub_card (Kg : Fin H.m → ℕ) {δg : Fin H.m → ℝ} (hδ : ∀ s, 0 < δg s) (s : Fin H.m)
    (k : Fin (I.grid s).nT) (r : Torus3D H.L → SRec) (K : Set ℝ) :
    (schedTsub I Kg δg s k r K).card ≤ 8 * (schedBox I s k).card ^ 3 * (2 * Kg s + 1) := by
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (entCuts_card _ _ _ _ _ _ (hδ s))
    (entCuts_card _ _ _ _ _ _ (hδ s))).trans (le_of_eq ?_))
  ring

/-- Constant of the size of a box. -/
def boxCard (B : ℕ) : ℝ := (44 * (B : ℝ) + 101) ^ 3

lemma one_le_boxCard (B : ℕ) : 1 ≤ boxCard B := by
  unfold boxCard
  exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) B; linarith)

/-- **Size of a box**: `O(t^-18)`. -/
theorem schedBox_card (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) :
    ((schedBox I s k).card : ℝ) ≤ boxCard I.B * (H.clock s.val) ^ (-18 : ℝ) := by
  have h0 : (schedBox I s k).card ≤ (2 * (2 * side H s.val + boxR H s.val I.B) + 1) ^ 3 :=
    (I.grid s).enl_card_le k _
  have hX := one_le_clock_rpow H s.val (show (0 : ℝ) ≤ 6 by norm_num)
  have h1 := two_side_add_boxR_le H s.val I.B
  have h4 : ((2 * (2 * side H s.val + boxR H s.val I.B) + 1 : ℕ) : ℝ) ≤
      (44 * (I.B : ℝ) + 101) * (H.clock s.val) ^ (-6 : ℝ) := by
    push_cast at h1 ⊢
    linarith
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 3
  have h6 : ((H.clock s.val) ^ (-6 : ℝ)) ^ 3 = (H.clock s.val) ^ (-18 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (H.clock_pos _).le]; norm_num
  rw [mul_pow, h6] at h5
  exact (by exact_mod_cast h0 : ((schedBox I s k).card : ℝ) ≤
    ((2 * (2 * side H s.val + boxR H s.val I.B) + 1 : ℕ) : ℝ) ^ 3).trans h5

/-- **Logarithm of a polynomial number of cuts**: `n = O(t^-a)` sites and `K = O(t^-d)` levels give
`log (4 m n³ (2 K + 1) + 1) ≤ C (1 + z)`, with `C` free of the horizon and of the clock. -/
theorem log_cuts_le (H : HorizonConfig P) {s j : ℕ} (hsj : s ≤ j) {n K m : ℕ} {c k a d : ℝ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hn : (n : ℝ) ≤ c * (H.clock s) ^ (-a)) (hK : (K : ℝ) ≤ k * (H.clock s) ^ (-d)) :
    Real.log ((4 * m * n ^ 3 * (2 * K + 1) + 1 : ℕ) : ℝ) ≤
      (Real.log ((12 * m + 1) * c ^ 3 * k) + (3 * a + d)) * (1 + H.zClock j) := by
  have ht := H.clock_pos s
  have hAn : (0 : ℝ) ≤ (H.clock s) ^ (-a) := Real.rpow_nonneg ht.le _
  have hA := one_le_clock_rpow H s ha
  have hD := one_le_clock_rpow H s hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set X := (H.clock s) ^ (-a) with hX
  set Y := (H.clock s) ^ (-d) with hY
  have h3 : (n : ℝ) ^ 3 ≤ c ^ 3 * X ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3
  have hkY : 1 ≤ k * Y := one_le_mul_of_one_le_of_one_le hk hD
  have h4 : 2 * (K : ℝ) + 1 ≤ 3 * (k * Y) := by linarith
  have hcX : 1 ≤ c ^ 3 * X ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hA)
  have h5 : ((4 * m * n ^ 3 * (2 * K + 1) + 1 : ℕ) : ℝ) ≤
      ((12 * m + 1) * c ^ 3 * k) * (X ^ 3 * Y) := by
    push_cast
    have e1 : 4 * (m : ℝ) * (n : ℝ) ^ 3 * (2 * K + 1) ≤ 4 * m * (c ^ 3 * X ^ 3) * (3 * (k * Y)) := by
      gcongr
    have e2 : 1 ≤ (c ^ 3 * X ^ 3) * (k * Y) := one_le_mul_of_one_le_of_one_le hcX hkY
    calc _ ≤ 4 * (m : ℝ) * (c ^ 3 * X ^ 3) * (3 * (k * Y)) + (c ^ 3 * X ^ 3) * (k * Y) := add_le_add e1 e2
      _ = _ := by ring
  have hC : 1 ≤ (12 * (m : ℝ) + 1) * c ^ 3 * k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hc)) hk
  have hz : X ^ 3 * Y = Real.exp ((3 * a + d) * H.zClock s) := by
    rw [exp_mul_zClock, hX, hY, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  have hpos : (0 : ℝ) < ((4 * m * n ^ 3 * (2 * K + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h6 := Real.log_le_log hpos h5
  rw [hz, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h6
  have hz0 := zClock_nonneg P H j
  have hzm := zClock_mono P H hsj
  have hl := Real.log_nonneg hC
  have h7 : (3 * a + d) * H.zClock s ≤ (3 * a + d) * H.zClock j :=
    mul_le_mul_of_nonneg_left hzm (by positivity)
  nlinarith [mul_nonneg hl hz0]

/-- Uniform number of cuts of a tile of stage `s`. -/
def tileCutBd (I : SchedInp P H) (Kg : Fin H.m → ℕ) (s : Fin H.m) : ℕ :=
  4 * 2 * (Finset.univ.sup fun k : Fin (I.grid s).nT => (schedBox I s k).card) ^ 3 * (2 * Kg s + 1)

/-- **The bound `CutBd.tile`.** -/
theorem schedTsub_card_le (Kg : Fin H.m → ℕ) {δg : Fin H.m → ℝ} (hδ : ∀ s, 0 < δg s) (s : Fin H.m)
    (k : Fin (I.grid s).nT) (r : Torus3D H.L → SRec) (K : Set ℝ) :
    (schedTsub I Kg δg s k r K).card ≤ tileCutBd I Kg s := by
  refine (schedTsub_card Kg hδ s k r K).trans ?_
  unfold tileCutBd
  have h := Finset.le_sup (f := fun k : Fin (I.grid s).nT => (schedBox I s k).card) (Finset.mem_univ k)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))

/-- Constant of the logarithm of the number of tile cuts. -/
def tileCutC (B : ℕ) (kg d : ℝ) : ℝ := Real.log ((12 * 2 + 1) * boxCard B ^ 3 * kg) + (3 * 18 + d)

/-- **`log (M + 1) ≤ C (1 + z_{s+1})`** for the tile cuts; `C` depends on `B` and on the grid only. -/
theorem schedTsub_log (I : SchedInp P H) (Kg : Fin H.m → ℕ) {kg d : ℝ} (hkg : 1 ≤ kg) (hd : 0 ≤ d)
    (hK : ∀ s : Fin H.m, (Kg s : ℝ) ≤ kg * (H.clock s.val) ^ (-d)) (s : Fin H.m) :
    Real.log ((tileCutBd I Kg s + 1 : ℕ) : ℝ) ≤ tileCutC I.B kg d * (1 + H.zClock (s.val + 1)) := by
  set n := Finset.univ.sup fun k : Fin (I.grid s).nT => (schedBox I s k).card with hn
  have h1 : (n : ℝ) ≤ boxCard I.B * (H.clock s.val) ^ (-18 : ℝ) := by
    have h0 : 0 ≤ boxCard I.B * (H.clock s.val) ^ (-18 : ℝ) :=
      mul_nonneg (zero_le_one.trans (one_le_boxCard _)) (Real.rpow_nonneg (H.clock_pos _).le _)
    have h2 : n ≤ ⌊boxCard I.B * (H.clock s.val) ^ (-18 : ℝ)⌋₊ :=
      Finset.sup_le fun k _ => Nat.le_floor (schedBox_card I s k)
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)
  have h := log_cuts_le H (Nat.le_succ s.val) (m := 2) (one_le_boxCard I.B) hkg (by norm_num) hd h1 (hK s)
  unfold tileCutBd tileCutC
  exact_mod_cast h

end

end Anderson3D.GapA.Sched
