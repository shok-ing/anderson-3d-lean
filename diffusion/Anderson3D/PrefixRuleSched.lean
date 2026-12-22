import Anderson3D.PrefixRuleTile
import Anderson3D.PrefixCouplingMean

/-!
# The rule for single tiles, for the concrete schedule on one torus

Two roots `t`, `t'` of one horizon differ by a multiple of the tile side.  Then the tiles at a position `w` are
translates of each other by `dv t t'`.

* `cfgM_sched`: the configurations; the only hypothesis on a definition is the order of the slots (`SlotOrd`).
* `seedM_sched`: the seeds, from `SampleMatch`.
* `tileM_sched`, `tileRes_sched`: decisions and written records agree if the records agree in the window.
* `tilingChart_shift`: `TilingChart`, from the statement about the cuts alone.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.GapA.Exec
  Anderson3D.GapA.Sched Anderson3D.GapAProb Anderson3D.SweepReset Anderson3D.Multiscale Anderson3D.PrefixTree
  Anderson3D.GapCGlue AndersonTools

noncomputable section

/-! ## The shift between two roots -/

section Chart

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L]

/-- The shift between the charts with roots `t` and `t'`. -/
def dv (L : ℕ) (t t' : Fin 3 → ℤ) : Torus3D L := fun a => ((t' a - t a : ℤ) : ZMod L)

lemma chart_dv (o : Torus3D L) (t t' z : Fin 3 → ℤ) : coordChart o t' z = coordChart o t z + dv L t t' := by
  funext a
  change o a + ((z a + t' a : ℤ) : ZMod L) = o a + ((z a + t a : ℤ) : ZMod L) + ((t' a - t a : ℤ) : ZMod L)
  push_cast; ring

lemma chartRel_dv {o : Torus3D L} {t t' : Fin 3 → ℤ} {V : Set (Fin 3 → ℤ)} {x x' : Torus3D L}
    (h : chartRel (coordChart o t) (coordChart o t') V x x') : x' = x + dv L t t' := by
  obtain ⟨z, -, rfl, rfl⟩ := h
  exact chart_dv o t t' z

lemma sh_of_match {o : Torus3D L} {t t' : Fin 3 → ℤ} {V : Set (Fin 3 → ℤ)} {A A' : Finset (Torus3D L)}
    (h : SetMatch (chartRel (coordChart o t) (coordChart o t') V) A A') : Sh (dv L t t') A A' := fun x =>
  ⟨fun hx => by
    obtain ⟨y, hy, hS⟩ := h.2 _ hx
    rwa [add_right_cancel (chartRel_dv hS)], fun hx => by
    obtain ⟨y, hy, hS⟩ := h.1 _ hx
    rwa [← chartRel_dv hS]⟩

/-- The corner of the tile at the position `w`. -/
def cornerOf (b : ℕ) (t w : Fin 3 → ℤ) : Fin 3 → ℤ := fun a => b * ((w a + t a) / b) - t a

lemma cornerOf_isCorner (b : ℕ) (t w : Fin 3 → ℤ) : IsCorner b t (cornerOf b t w) := fun a =>
  ⟨(w a + t a) / b, by unfold cornerOf; ring⟩

lemma cornerOf_quot {b : ℕ} (hb : 1 ≤ b) (t w : Fin 3 → ℤ) (a : Fin 3) :
    (cornerOf b t w a + t a) / (b : ℤ) = (w a + t a) / b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hb)
  unfold cornerOf
  rw [sub_add_cancel, Int.mul_ediv_cancel_left _ hb']

lemma dZ_cornerOf {b : ℕ} (hb : 1 ≤ b) (t w : Fin 3 → ℤ) : dZ w (cornerOf b t w) ≤ b :=
  dZ_le_of_quot hb (cornerOf_quot hb t w)

/-- The corner lies in the tile, seen from every root with the same position in the grid. -/
lemma tileOf_cornerOf {G : Grid L} {t t' w : Fin 3 → ℤ} (hd : ∀ a, (G.b : ℤ) ∣ t' a - t a)
    (h' : ∀ a, RegAx L G.b (w a + t' a)) :
    G.tileOf (coordChart G.o t' (cornerOf G.b t w)) = G.tileOf (coordChart G.o t' w) := by
  have hb' : (0 : ℤ) < G.b := by exact_mod_cast G.hb
  have hq : ∀ a, (cornerOf G.b t w a + t' a) / (G.b : ℤ) = (w a + t' a) / G.b := fun a => by
    rw [quot_shift (hd a), quot_shift (hd a), cornerOf_quot G.hb]
  refine (G.mem_tile).1 ((mem_tile_chart h' _).2 ⟨_, rfl, fun a => ?_, hq⟩)
  obtain ⟨c, hc⟩ := cornerOf_isCorner G.b t w a
  obtain ⟨e, he⟩ := hd a
  have h1 : cornerOf G.b t w a + t' a = G.b * (c + e) := by rw [mul_add, ← hc, ← he]; ring
  have h2 := hq a
  rw [h1, Int.mul_ediv_cancel_left _ hb'.ne'] at h2
  have h3 := Int.emod_add_mul_ediv (w a + t' a) G.b
  have h4 := Int.emod_nonneg (w a + t' a) hb'.ne'
  have h5 := (h' a).lt
  have h6 := Int.ediv_nonneg (h' a).1 hb'.le
  rw [h1, h2]
  exact ⟨mul_nonneg hb'.le h6, by linarith⟩

end Chart

/-! ## Seeds -/

section Emb

variable {P : ScaleParams} {H : HorizonConfig P}
variable {PC : Type} [Fintype PC] [DecidableEq PC] {PV : PC → Type} [∀ c, Fintype (PV c)] [∀ c, DecidableEq (PV c)]
  {Pp : Replay.FiniteProductSpace PC PV}

lemma fullEmb_slot : ∀ {s l : ℕ} {T : TileConfig P H s l} (S : TileSeedEmbedding P H PC PV Pp T)
    (ω : FullOmega H.L H.m PC PV) (j : Fin T.numSlots),
    seedAt ((fullEmb S).pull ω) j = S.slotDec j (ω (.inr (.inr (S.slotCoord j))))
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _ => rfl

lemma fullEmb_phys : ∀ {s l l' : ℕ} {T : TileConfig P H s l} {T' : TileConfig P H s l'}
    (S : TileSeedEmbedding P H PC PV Pp T) (S' : TileSeedEmbedding P H PC PV Pp T')
    {ω ω' : FullOmega H.L H.m PC PV} (x : {x // x ∈ T.U_phys}) (x' : {x // x ∈ T'.U_phys})
    (_ : ω (.inl x.1) = ω' (.inl x'.1)) (_ : ∀ n, ω (.inr (.inl (x.1, n))) = ω' (.inr (.inl (x'.1, n))))
    (r : Fin (H.m - s)), flipAt ((fullEmb S').pull ω') x' r = flipAt ((fullEmb S).pull ω) x r
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, ⟨0, _⟩ => h.symm
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, ⟨_ + 1, _⟩ => (h _).symm
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, h, _ => (h _).symm

end Emb

/-! ## The schedule -/

section Sched

variable {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H)

/-- The tile at position `w` seen from the root `t`. -/
abbrev tileAt (s : Fin H.m) (t w : Fin 3 → ℤ) : Fin (I.grid s).nT := (I.grid s).tileOf (coordChart (I.o s.val) t w)

/-- **The slot lists are translates.**  This is the one property of the order of the slots that is used. -/
def SlotOrd (s : Fin H.m) (t t' w : Fin 3 → ℤ) : Prop :=
  (I.cfg s (tileAt I s t' w) false).slotList = (I.cfg s (tileAt I s t w) false).slotList.map (· + dv H.L t t')

variable {I} {s : Fin H.m} {t t' w : Fin 3 → ℤ}

/-- No seam at `w`, seen from both roots. -/
def NoSeam (s : Fin H.m) (t t' w : Fin 3 → ℤ) : Prop :=
  ∀ a, RegAx H.L (side H s.val) (w a + t a) ∧ RegAx H.L (side H s.val) (w a + t' a)

lemma dvd_side (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (a : Fin 3) :
    ((side H s.val : ℕ) : ℤ) ∣ t' a - t a := (Dvd.intro_left (8 : ℤ) (by push_cast; rfl)).trans (hd a)

lemma nbhd_match (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hw : NoSeam s t t' w) (r : ℕ) :
    SetMatch (chartRel (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') (zball dZ w (side H s.val + r)))
      (I.nbhd s (tileAt I s t w) r) (I.nbhd s (tileAt I s t' w) r) :=
  tile_enl_match (G := I.grid s) (G' := I.grid s) rfl (dvd_side hd) (fun a => (hw a).1) (fun a => (hw a).2) r

lemma nbhd_shift (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hw : NoSeam s t t' w) (r : ℕ) :
    Sh (dv H.L t t') (I.nbhd s (tileAt I s t w) r) (I.nbhd s (tileAt I s t' w) r) := sh_of_match (nbhd_match hd hw r)

/-- **Configurations.** -/
theorem cfgM_sched (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hw : NoSeam s t t' w)
    (ho : SlotOrd I s t t' w) (aux : Bool) :
    CfgM (dv H.L t t') (I.cfg s (tileAt I s t w) aux) (I.cfg s (tileAt I s t' w) aux) where
  col := congrArg Fin.val (congrArg (Fin.castLE I.hNc) (colour_eq (G := I.grid s) (G' := I.grid s) rfl hd
    (fun a => (hw a).1) fun a => (hw a).2))
  slots := ho
  test := nbhd_shift hd hw _
  q0 := nbhd_shift hd hw _
  k0 := nbhd_shift hd hw _
  phys := nbhd_shift hd hw _
  cap := rfl
  aux := rfl

/-- **Seeds**, at the corner of a tile. -/
theorem seedM_corner {z₀ : Fin 3 → ℤ} {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hw : NoSeam s t t' w) (hc : IsCorner (side H s.val) t w)
    (hN : dZ z₀ w + (side H s.val + cascR H s.val I.B) ≤ N) :
    SeedM (dv H.L t t') ((fullEmb ((privFam I).S s (tileAt I s t w))).pull ω)
      ((fullEmb ((privFam I).S s (tileAt I s t' w))).pull ω') where
  slot := fun j j' hj => by
    rw [fullEmb_slot, fullEmb_slot]
    exact (hω.seed w (by omega) s s rfl hsJ hc j j' hj.symm).symm
  phys := fun x hx hx' r => by
    obtain ⟨y, -, z, hz, rfl, -⟩ := (nbhd_match (I := I) hd hw (cascR H s.val I.B)).1 x hx
    have hz' : dZ z₀ z ≤ N := (dZ_triangle le_rfl hz).trans hN
    have e : coordChart (I.o s.val) t z + dv H.L t t' = coordChart (I.o 0) t' z := by rw [← chart_dv, h0]
    refine fullEmb_phys _ _ _ _ ?_ (fun n => ?_) r
    · change ω (.inl (coordChart (I.o s.val) t z)) = ω' (.inl (coordChart (I.o s.val) t z + dv H.L t t'))
      rw [e, h0]; exact hω.sign z hz'
    · change ω (.inr (.inl (coordChart (I.o s.val) t z, n))) =
        ω' (.inr (.inl (coordChart (I.o s.val) t z + dv H.L t t', n)))
      rw [e, h0]; exact hω.flip z hz' n n rfl

/-- **Seeds** at every position. -/
theorem seedM_sched {z₀ : Fin 3 → ℤ} {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (hN : dZ z₀ w + (2 * side H s.val + cascR H s.val I.B) ≤ N) :
    SeedM (dv H.L t t') ((fullEmb ((privFam I).S s (tileAt I s t w))).pull ω)
      ((fullEmb ((privFam I).S s (tileAt I s t' w))).pull ω') := by
  have hw := hreg w (by omega)
  have h1 := dZ_triangle (le_refl (dZ z₀ w)) (dZ_cornerOf (side_pos H s.val) t w)
  have h2 : tileAt I s t (cornerOf (side H s.val) t w) = tileAt I s t w :=
    tileOf_cornerOf (G := I.grid s) (t := t) (fun a => by rw [sub_self]; exact dvd_zero _) fun a => (hw a).1
  have h3 : tileAt I s t' (cornerOf (side H s.val) t w) = tileAt I s t' w :=
    tileOf_cornerOf (G := I.grid s) (t := t) (dvd_side hd) fun a => (hw a).2
  have h4 := seedM_corner hω h0 hsJ hd (hreg _ (h1.trans (by omega))) (cornerOf_isCorner _ t w) (by omega)
  rwa [h2, h3] at h4

/-- **Matching tiles of the schedule.** -/
theorem tileM_sched {z₀ : Fin 3 → ℤ} {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (hN : dZ z₀ w + (2 * side H s.val + cascR H s.val I.B) ≤ N) (ho : SlotOrd I s t t' w) (A : ℝ) :
    TileM (dv H.L t t') (sched (privFam I) A stageSign s) (sched (privFam I) A stageSign s) (tileAt I s t w)
      (tileAt I s t' w) ω ω' where
  main := cfgM_sched hd (hreg w (by omega)) ho false
  retry := cfgM_sched hd (hreg w (by omega)) ho true
  seed := seedM_sched hω h0 hsJ hd hreg hN
  A := rfl

lemma side_cascR_le_boxR (H : HorizonConfig P) (s B : ℕ) : side H s + cascR H s B ≤ boxR H s B := by
  unfold boxR testR; omega

/-- **Decisions and written records.**  If the records agree on the window around the tile, then the tiles give equal
answers, equal retries and translated records. -/
theorem tileRes_sched {z₀ : Fin 3 → ℤ} {N J M : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (hM : dZ z₀ w + (side H s.val + boxR H s.val I.B) ≤ M) (hN : M ≤ N) (ho : SlotOrd I s t t' w) (A : ℝ)
    {tsub tsub' : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ} {r r' : Torus3D H.L → SRec}
    (hr : RecMatch (chartRel (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') (zball dZ z₀ M)) Eq r r') (e : ℝ) :
    let D := schedLoc (privFam I) A s tsub
    let D' := schedLoc (privFam I) A s tsub'
    ((tileRes D' (tileAt I s t' w) ω' r' e).1.accept = (tileRes D (tileAt I s t w) ω r e).1.accept ∧
      RetryM (dv H.L t t') (tileRes D (tileAt I s t w) ω r e).1.retry (tileRes D' (tileAt I s t' w) ω' r' e).1.retry) ∧
    ShF (dv H.L t t') (tileRes D (tileAt I s t w) ω r e).2 (tileRes D' (tileAt I s t' w) ω' r' e).2 := by
  have h1 := side_cascR_le_boxR H s.val I.B
  have hw := hreg w (by omega)
  refine tileRes_shift (tileM_sched hω h0 hsJ hd hreg (by omega) ho A) rfl (nbhd_shift hd hw _) e fun x hx => ?_
  obtain ⟨y, -, z, hz, rfl, -⟩ := (nbhd_match (I := I) hd hw (boxR H s.val I.B)).1 x hx
  rw [← chart_dv]
  exact (hr _ _ ⟨z, (dZ_triangle le_rfl hz).trans hM, rfl, rfl⟩).symm

/-- **The chart of a sweep under a shift**, from the statement about the cuts of single tiles alone. -/
theorem tilingChart_shift {z₀ : Fin 3 → ℤ} {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (ho : ∀ w, dZ z₀ w ≤ N → SlotOrd I s t t' w) (A : ℝ)
    {tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ}
    (hcut : ∀ w M, dZ z₀ w + (side H s.val + boxR H s.val I.B) ≤ M → M ≤ N → ∀ r r',
      RecMatch (chartRel (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') (zball dZ z₀ M)) Eq r r' →
      tsub (tileAt I s t w) r = tsub (tileAt I s t' w) r') :
    TilingChart (schedLoc (privFam I) A s tsub) (schedLoc (privFam I) A s tsub) ω ω' (I.color s) (I.color s)
      (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') dZ z₀ N
      (testR H s.val I.B + (side H s.val + boxR H s.val I.B)) :=
  tilingChart_sched (privFam I) (privFam I) A A s s rfl rfl rfl hd hreg fun w M hM hN r r' hr =>
    ⟨hcut w M hM hN r r' hr, fun e x x' hx _ _ => by
      rw [chartRel_dv hx]
      exact ((tileRes_sched hω h0 hsJ hd hreg hM hN (ho w (by omega)) A hr e).2 x).symm⟩

end Sched

end

end Anderson3D.PrefixRule
