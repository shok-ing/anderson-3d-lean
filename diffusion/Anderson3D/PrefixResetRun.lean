import Anderson3D.PrefixResetState
import Anderson3D.PrefixResetOne
import Anderson3D.PrefixResetLevel
import Anderson3D.PrefixLimResetKind

/-!
# The state after the stored reset `resetLoc`, along the limit

* `l1B_image` : a ball of the torus is the image of a finite set of positions which does not depend on the side;
* `cutsBand_of` : cuts which are stable in `[-8, 8]` and mesh points there are stable in the band, with values in `𝓔`;
* `resetLoc_state` : **the reset `resetLoc` carries `StateOn` on `W` to `StateOn` on `W'`**, if the cubes of radius
  `(M + 1) R + 1` about the positions of `W'` lie in `W`.  Here `R` is the radius of the boxes and `M` the number of levels.  The
  only fact about the run is `ResetGood` at all energies of the band (`exists_resetGood`).

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixReset

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapLoc Anderson3D.GapCRow
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixCommit Anderson3D.Operator Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

/-- **Balls are images of a fixed finite set of positions.** -/
lemma l1B_image {L : ℕ} [NeZero L] {r : ℕ} (hL : 4 * r ≤ L) (o : Torus3D L) (t z : Site3D) :
    l1B (coordChart o t z) r = ((winB z r).filter fun w => l1Z z w ≤ r).image (coordChart o t) := by
  classical
  have hz : z ∈ winB z r := mem_winB.2 (by rw [dZ_self]; exact Nat.zero_le _)
  have h1 : ∀ w (hw : w ∈ winB z r), torusL1Dist L (coordChart o t z) (coordChart o t w) = l1Z z w := fun w hw =>
    winF_l1 (z₀ := z) hL o t ⟨z, hz⟩ ⟨w, hw⟩
  ext y
  rw [Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨w, -, rfl⟩ := winF_cov (z₀ := z) (N := r) (r := r) (R := r) o t (v := ⟨z, hz⟩) (by rw [dZ_self, Nat.zero_add]) le_rfl y hy
    exact ⟨w.1, Finset.mem_filter.2 ⟨w.2, (h1 w.1 w.2).symm.le.trans (mem_l1B.1 hy)⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw
    exact mem_l1B.2 ((h1 w hw.1).le.trans hw.2)

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {u v : ℝ} {𝓔 : Set ℝ}

/-- The cuts which a step adds, in the band. -/
theorem cutsBand_of {A : ℝ → X → Finset ℝ} (hmesh : meshSet ⊆ 𝓔) (hu : -8 ≤ u) (hv : v ≤ 8) (h : CutsOn l C A)
    (hm : ∀ κ ∈ C, ∀ᶠ x in l κ, MeshCuts (A κ x)) : CutsBand l C u v 𝓔 A := by
  refine StableIn.of ((h.band hu hv).stable.congr fun κ _ => Eventually.of_forall fun x => ?_) fun κ hκ => (hm κ hκ).mono fun x hx c hc => ?_
  · ext c; rw [mem_bandF, Finset.mem_filter]; rfl
  · obtain ⟨h1, h2⟩ := mem_bandF.1 (Finset.mem_coe.1 hc)
    exact hmesh (hx c h1 (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩))

variable {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)] {o : ∀ κ x, Torus3D (L κ x)} {τ : ℝ → X → Site3D}

omit [∀ κ, NeBot (l κ)] in
/-- The records in a cube, as the environment of a stored reset. -/
lemma tameWin_rec {z : Site3D} {N R : ℕ} {t : ℝ → X → ℝ} {r : ∀ κ x, Torus3D (L κ x) → SRec}
    (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop) (ht : TameOn l C t)
    (hr : ∀ w, dZ z w ≤ N + 1 → RecOn l C fun κ x => r κ x (coordChart (o κ x) (τ κ x) w))
    (hell : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ i, (r κ x i).site.kind ≠ .terminal → c ≤ (r κ x i).site.ℓ) (E : ℝ) :
    TameWin l C (fun κ x => recEnv (t κ x) E (r κ x)) o τ z N R where
  side κ hκ := (hL κ hκ).eventually_ge_atTop _
  kind w hw := (hr w (by omega)).kind
  a w hw := (hr w (by omega)).a
  ell w hw := (hr w (by omega)).ell
  ell_pos κ hκ := let ⟨c, hc, h⟩ := hell κ hκ
    ⟨c, hc, h.mono fun x hx w _ hk => hx _ (by
      change (r κ x (coordChart (o κ x) (τ κ x) w)).site.kind = _ at hk
      rw [hk]; exact fun h => by cases h)⟩
  rS w hw := (hr w (by omega)).rStored
  t := ht
  E := TameOn.const E
  trim w hw w' hw' := trim_of_kind (N := N) hL (fun w hw => (hr w hw).kind) hw hw'

/-- **The state after the reset `resetLoc`.** -/
theorem resetLoc_state (h𝓔 : Energies u v 𝓔) (hmesh : meshSet ⊆ 𝓔) (hu : -8 ≤ u) (hv : v ≤ 8) {Ω : ℝ → X → Type} {ω : ∀ κ x, Ω κ x}
    {p : ∀ κ x, (Torus3D (L κ x) → Finset ℝ) × (ℝ → Torus3D (L κ x) → SRec)} {W W' : Set Site3D} {kf : ℝ → X → Factor}
    {D c_r t : ℝ → X → ℝ} {R M : ℕ} {g : SRec → SRec} (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop)
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (ht : TameOn l C t) (ht0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ t κ x)
    (hR : ∀ κ ∈ C, ∀ᶠ x in l κ, resetRad (t κ x) = R) (hM : ∀ κ ∈ C, ∀ᶠ x in l κ, resetDepth (D κ x) (t κ x) = M)
    (hK : StableOn l C fun κ x => resetK (c_r κ x) (t κ x))
    (hg : ∀ r : ℝ → X → SRec, RecOn l C r → RecOn l C fun κ x => g (r κ x))
    (hp : StateOn l C u v 𝓔 W (fun κ x => coordChart (o κ x) (τ κ x)) p) (hW : ∀ z ∈ W', ∀ w, dZ z w ≤ (M + 1) * R + 1 → w ∈ W)
    (hgood : ∀ κ ∈ C, ∃ c > 0, ∃ c' > 0, ∀ᶠ x in l κ, ∃ b : ℝ, 4 * (Nat.ceil (2 * b) + 2) + 2 < L κ x ∧
      ∀ e ∈ Ioo u v, ResetGood c c' b (kf κ x) (D κ x) (c_r κ x) (t κ x) (fun y => g ((p κ x).2 e y)) e) :
    StateOn l C u v 𝓔 W' (fun κ x => coordChart (o κ x) (τ κ x)) fun κ x =>
      stepPair ((resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)).layer (Ω κ x) g) u v (ω κ x) (p κ x) := by
  classical
  have h3 : ∀ κ ∈ C, ∀ᶠ x in l κ, 3 ≤ L κ x := fun κ hκ => (hL κ hκ).eventually_ge_atTop 3
  have hOK : ∀ κ ∈ C, ∀ᶠ x in l κ, ResetLocOK (resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)) := fun κ hκ =>
    (h3 κ hκ).mono fun x hx => resetLocOK hx _ _ _ _
  obtain ⟨N, hN⟩ : ∃ N, N = (M + 1) * R := ⟨_, rfl⟩
  have hNM : M * R + R = N := by rw [hN]; ring
  rw [← hN] at hW
  have hbig : ∀ κ ∈ C, ∀ᶠ x in l κ, 4 * N ≤ L κ x := fun κ hκ => (hL κ hκ).eventually_ge_atTop _
  -- records and environment about one position
  have hrec : ∀ z ∈ W', ∀ e ∈ 𝓔, e ∈ Ioo u v → ∀ w, dZ z w ≤ N + 1 →
      RecOn l C fun κ x => g ((p κ x).2 e (coordChart (o κ x) (τ κ x) w)) := fun z hz e he he' w hw =>
    hg _ (hp.recs w (hW z hz w hw) e he he')
  have hell : ∀ e ∈ Ioo u v, ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ i, (g ((p κ x).2 e i)).site.kind ≠ .terminal →
      c ≤ (g ((p κ x).2 e i)).site.ℓ := fun e he κ hκ =>
    let ⟨_, _, c', hc', h⟩ := hgood κ hκ
    ⟨c', hc', h.mono fun _ ⟨_, _, hx⟩ => (hx e he).ell⟩
  have hwin : ∀ z ∈ W', ∀ e ∈ 𝓔, e ∈ Ioo u v → ∀ E : ℝ,
      TameWin l C (fun κ x => recEnv (t κ x) E fun y => g ((p κ x).2 e y)) o τ z N R := fun z hz e he he' E =>
    tameWin_rec hL ht (hrec z hz e he he') (hell e he') E
  refine reset_step h𝓔 hOK hg hp (fun z hz => hW z hz z (by rw [dZ_self]; exact Nat.zero_le _)) (fun z hz => ?_)
    (fun z hz e he he' => ?_) fun z hz e he he' => ?_
  · -- the input cuts
    refine CutsBand.window (N := (winB z N).filter fun w => l1Z z w ≤ N) (f := fun κ x => coordChart (o κ x) (τ κ x))
      (fun κ hκ => ?_) fun w hw => hp.cuts w (hW z hz w ?_)
    · filter_upwards [hR κ hκ, hM κ hκ, hbig κ hκ] with x h1 h2 h4
      change l1B _ ((resetDepth (D κ x) (t κ x) + 1) * resetRad (t κ x)) = _
      rw [h1, h2, ← hN]
      exact l1B_image h4 _ _ _
    · exact (mem_winB.1 (Finset.mem_filter.1 hw).1).trans (Nat.le_succ _)
  · -- the cuts of the reset
    have hC : OwnMid l C u v (fun κ x => resetIn (resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)) (p κ x)
        (coordChart (o κ x) (τ κ x) z)) e ⊆ C := fun κ hκ => hκ.1
    refine CutsBand.mono (cutsBand_of hmesh hu hv ?_ fun κ _ => Eventually.of_forall fun x => meshCuts_resetCuts _ _ _ _ _) hC
    have h := hwin z hz e he he' 0
    have hr := h.toRec
    have hz0 : dZ z z + M * R ≤ N := by rw [dZ_self]; omega
    have hzN : z ∈ winB z N := mem_winB.2 (by rw [dZ_self]; exact Nat.zero_le _)
    refine cutsOn_resetCuts (st := fun κ x => recEnv (t κ x) 0 fun y => g ((p κ x).2 e y))
      (f := fun κ x => winF (z₀ := z) (N := N) (o κ x) (τ κ x)) (i := ⟨z, hzN⟩) (J := {w | l1Z z w.1 ≤ M * R}) hr.inj ?_ ?_ ?_ ?_ ?_ hr.adj hr.kind
      hr.a (fun w => h.rS w.1 (mem_winB.1 w.2)) ht ht0 ?_ hkf hK
    · refine (stableOn_const fun w : {w // w ∈ winB z N} => decide (l1Z z w.1 ≤ M * R)).congr fun κ hκ => ?_
      filter_upwards [hR κ hκ, hM κ hκ, hbig κ hκ] with x h1 h2 h4
      funext w
      refine decide_eq_decide.2 ?_
      change _ ↔ _ ∈ l1B _ (resetDepth (D κ x) (t κ x) * resetRad (t κ x))
      rw [h1, h2, mem_l1B, winF_l1 h4]
      rfl
    · intro κ hκ
      filter_upwards [hR κ hκ, hM κ hκ] with x h1 h2 y hy
      change y ∈ l1B _ (resetDepth (D κ x) (t κ x) * resetRad (t κ x)) at hy
      rw [h1, h2] at hy
      obtain ⟨w, -, e⟩ := winF_cov (z₀ := z) (N := N) (r := N) (R := M * R) (o κ x) (τ κ x) (v := ⟨z, hzN⟩) hz0 le_rfl y hy
      exact ⟨w, e⟩
    · intro κ hκ
      filter_upwards [hR κ hκ, hM κ hκ] with x h1 h2 y hy y' hy'
      change y ∈ l1B _ (resetDepth (D κ x) (t κ x) * resetRad (t κ x)) at hy
      change y' ∈ l1B y (resetRad (t κ x)) at hy'
      rw [h1, h2] at hy
      rw [h1] at hy'
      have hy2 : y' ∈ l1B (winF (z₀ := z) (N := N) (o κ x) (τ κ x) ⟨z, hzN⟩) N := by
        rw [mem_l1B] at hy hy' ⊢
        exact (torusL1Dist_triangle _ _ y _).trans ((Nat.add_le_add hy hy').trans hNM.le)
      obtain ⟨w, -, e⟩ := winF_cov (z₀ := z) (N := N) (r := N) (R := N) (o κ x) (τ κ x) (v := ⟨z, hzN⟩)
        (by rw [dZ_self, Nat.zero_add]) le_rfl y' hy2
      exact ⟨w, e⟩
    · intro κ hκ
      filter_upwards [hR κ hκ, hM κ hκ, hbig κ hκ] with x h1 h2 h4 w hw
      change _ ∈ l1B _ (resetDepth (D κ x) (t κ x) * resetRad (t κ x)) at hw
      rw [h1, h2, mem_l1B, winF_l1 h4] at hw
      exact hw
    · intro w hw
      have hw1 : dZ z w.1 + R ≤ N := (Nat.add_le_add_right ((dZ_le_l1Z z w.1).trans hw) R).trans hNM.le
      refine (StableOn.pi fun w' : {w // w ∈ winB z N} => h.trim w.1 hw1 w'.1 (mem_winB.1 w'.2)).congr fun κ hκ => ?_
      filter_upwards [hR κ hκ] with x h1
      change _ = fun j => decide (_ ∈ trimBox (l1B _ (resetRad (t κ x))) _)
      rw [h1]
      rfl
    · intro κ hκ
      obtain ⟨c, hc, c', -, h1⟩ := hgood κ hκ
      obtain ⟨c₀, hc₀, h2⟩ := ht0 κ hκ
      refine ⟨c₀ * c, mul_pos hc₀ hc, ?_⟩
      filter_upwards [h1, h2] with x ⟨b, h5, h6⟩ h7
      refine ⟨b, h5, (h6 e he').met, fun y _ y' _ hy' => ?_⟩
      exact mul_le_mul h7 ((h6 e he').stored y' (GapLoc.mem_active_iff.1 hy')) hc.le (hc₀.le.trans h7)
  · -- the value
    obtain ⟨C', hCe⟩ : ∃ C', C' = OwnMid l C u v (fun κ x => resetOut (resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)) g (ω κ x)
        (p κ x) (coordChart (o κ x) (τ κ x) z)) e := ⟨_, rfl⟩
    rw [← hCe]
    have hC : C' ⊆ C := fun κ hκ => by rw [hCe] at hκ; exact hκ.1
    have h : TameWin l C' (fun κ x => recEnv (t κ x) e fun y => g ((p κ x).2 e y)) o τ z N R :=
      tameWin_rec (fun κ hκ => hL κ (hC hκ)) (ht.mono hC) (fun w hw => (hrec z hz e he he' w hw).mono hC)
        (fun κ hκ => hell e he' κ (hC hκ)) e
    have hz0 : dZ z z + M * R ≤ N := by rw [dZ_self]; omega
    refine (h.reset (M := M) (v := z) (fun κ hκ => ?_) hz0).congr fun κ hκ => ?_
    · obtain ⟨c, hc, c', -, h1⟩ := hgood κ (hC hκ)
      obtain ⟨c₀, hc₀, h2⟩ := ht0 κ (hC hκ)
      have hown := hκ
      rw [hCe] at hown
      refine ⟨c₀ * c, mul_pos hc₀ hc, ?_⟩
      filter_upwards [h1, h2, hown.2, hR κ (hC hκ), hM κ (hC hκ), hbig κ (hC hκ), hOK κ (hC hκ), hp.const κ (hC hκ)] with
        x ⟨b, h5, h6⟩ h7 h8 h9 h10 h11 h12 h13
      refine ⟨b, h5, (h6 e he').met, fun k hk w hw hwa => ?_⟩
      -- the energy is no cut of this site
      have hn : e ∉ resetOut (resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)) g (ω κ x) (p κ x) (coordChart (o κ x) (τ κ x) z) :=
        fun h => by
          have h14 := (mid_cell (F := bandF u v (resetOut (resetLoc (L κ x) (kf κ x) (D κ x) (c_r κ x) (t κ x)) g (ω κ x) (p κ x)
            (coordChart (o κ x) (τ κ x) z))) he'.1 he'.2.le).2.1
          rw [h8] at h14
          exact h14 (mem_bandF.2 ⟨h, he'⟩)
      have hn' : e ∉ resetCuts (kf κ x) (D κ x) (c_r κ x) (recEnv (t κ x) 0 fun y => g ((p κ x).2 e y))
          (coordChart (o κ x) (τ κ x) z) :=
        notMem_sub_of_ancCuts (h12.reads (Ω κ x) g) h13 hn (sameCell_refl' _ e)
      have hwN : w ∈ winB z N := mem_winB.2 ((dZ_le_l1Z z w).trans (by omega))
      have hzN : z ∈ winB z N := mem_winB.2 (by rw [dZ_self]; exact Nat.zero_le _)
      have h15 : torusL1Dist (L κ x) (coordChart (o κ x) (τ κ x) z) (coordChart (o κ x) (τ κ x) w) = l1Z z w :=
        winF_l1 (z₀ := z) h11 _ _ ⟨z, hzN⟩ ⟨w, hwN⟩
      have h16 := (h6 e he').level _ hn' k (coordChart (o κ x) (τ κ x) w) (GapLoc.mem_active_iff.1 hwa) (by rw [h15, h9, h10]; exact hw)
      have h17 : resetBall (L := L κ x) (t κ x) = fun y => l1B y R := by funext y; unfold resetBall; rw [h9]
      rw [h17] at h16
      exact mul_le_mul h7 h16 hc.le (hc₀.le.trans h7)
    · filter_upwards [hR κ (hC hκ), hM κ (hC hκ)] with x h9 h10
      have h17 : resetBall (L := L κ x) (t κ x) = fun y => l1B y R := by funext y; unfold resetBall; rw [h9]
      change _ = storedReset (resetBall (t κ x)) (resetDepth (D κ x) (t κ x)) _ _
      rw [h17, h10]

end

end Anderson3D.PrefixReset
