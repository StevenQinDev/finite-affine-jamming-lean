import FiniteAffineJamming.HorizontalAveraging

/-!
# Reindexing the bi-infinite stack at a layer

Moving the origin to any layer translates the packing without changing its labels within
each FCC layer. This identifies observations on any slab with those on a slab at the origin.
-/

noncomputable section

namespace FiniteAffineJamming

/-- The gap word seen from layer `k`. -/
def shiftLayers (ξ : ℤ → LayerType) (k : ℤ) : ℤ → LayerType := fun n ↦ ξ (k + n)

private theorem cumReal_reindex (f : ℤ → ℝ) (k n : ℤ) :
    cumReal f (k + n) = cumReal f k + cumReal (fun j ↦ f (k + j)) n := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => simp [cumReal_zero]
    | succ m ih =>
      change cumReal f (k + ((m + 1 : ℕ) : ℤ)) =
        cumReal f k + cumReal (fun j ↦ f (k + j)) ((m + 1 : ℕ) : ℤ)
      rw [Nat.cast_succ, ← add_assoc, cumReal_succ, cumReal_succ]
      change cumReal f (k + (m : ℤ)) =
        cumReal f k + cumReal (fun j ↦ f (k + j)) (m : ℤ) at ih
      rw [ih]
      ring
  | negSucc m =>
    induction m with
    | zero =>
      have hl := cumReal_succ f (k + Int.negSucc 0)
      have hr := cumReal_succ (fun j ↦ f (k + j)) (Int.negSucc 0)
      rw [show k + Int.negSucc 0 + 1 = k by omega] at hl
      rw [show Int.negSucc 0 + 1 = 0 by decide, cumReal_zero] at hr
      linarith only [hl, hr]
    | succ m ih =>
      have hl := cumReal_succ f (k + Int.negSucc (m + 1))
      have hr := cumReal_succ (fun j ↦ f (k + j)) (Int.negSucc (m + 1))
      rw [show k + Int.negSucc (m + 1) + 1 = k + Int.negSucc m by omega] at hl
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega] at hr
      linarith only [hl, hr, ih]

theorem cumHeight_reindex (ξ : ℤ → LayerType) (k n : ℤ) :
    cumHeight ξ (k + n) = cumHeight ξ k + cumHeight (shiftLayers ξ k) n :=
  cumReal_reindex _ _ _

theorem cumShift_reindex (ξ : ℤ → LayerType) (k n : ℤ) :
    cumShift ξ (k + n) = add3 (cumShift ξ k) (cumShift (shiftLayers ξ k) n) := by
  exact Prod.ext (cumReal_reindex (fun j ↦ (layerShift (ξ j)).1) k n)
    (Prod.ext (cumReal_reindex (fun j ↦ (layerShift (ξ j)).2.1) k n)
      (cumReal_reindex (fun j ↦ (layerShift (ξ j)).2.2) k n))

/-- Physical displacement of the layer origin at index `k`. -/
def stackLayerOrigin (ξ : ℤ → LayerType) (k : ℤ) : EuclideanSpace ℝ (Fin 4) :=
  let s := cumShift ξ k
  toEuclidean4 (s.1, s.2.1, s.2.2, cumHeight ξ k)

theorem sphereCenter_reindex (ξ : ℤ → LayerType) (k n : ℤ) (p : FCCPoint) :
    toEuclidean4 (sphereCenter ξ (k + n) p) =
      stackLayerOrigin ξ k + toEuclidean4 (sphereCenter (shiftLayers ξ k) n p) := by
  simp only [stackLayerOrigin, sphereCenter, cumShift_reindex, cumHeight_reindex, toEuclidean4,
    ← WithLp.toLp_add]
  apply congrArg (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
  funext i
  fin_cases i <;> simp [add3] <;> ring

/-- Actual ball counts are unchanged by translating the origin and shifting the gap labels. -/
theorem discreteWindowCount_reindex (ξ : ℤ → LayerType) (k : ℤ)
    (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) :
    discreteWindowCount (shiftLayers ξ k) y R =
      discreteWindowCount ξ (stackLayerOrigin ξ k + y) R := by
  let e : (ℤ × FCCPoint) ≃ (ℤ × FCCPoint) :=
    Equiv.prodCongr (Equiv.addLeft k) (Equiv.refl _)
  have hm (p : ℤ × FCCPoint) : p ∈ windowIndices (shiftLayers ξ k) y R ↔
      e p ∈ windowIndices ξ (stackLayerOrigin ξ k + y) R := by
    change dist (toEuclidean4 (sphereCenter (shiftLayers ξ k) p.1 p.2)) y ≤ R ↔
      dist (toEuclidean4 (sphereCenter ξ (k + p.1) p.2)) (stackLayerOrigin ξ k + y) ≤ R
    rw [sphereCenter_reindex, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
  unfold discreteWindowCount
  apply Set.ncard_congr (fun p _ ↦ e p)
  · intro p hp
    exact (hm p).mp hp
  · intro p q _ _ he
    exact e.injective he
  · intro q hq
    exact ⟨e.symm q, (hm (e.symm q)).mpr (by simpa only [Equiv.apply_symm_apply] using hq),
      e.apply_symm_apply q⟩

private theorem windowCenterAt_add_horizontal (g x : Fin 3 → ℝ) (t : ℝ) :
    windowCenterAt (g + x) t = windowCenterAt g 0 + windowCenterAt x t := by
  simp only [windowCenterAt, toEuclidean4, ← WithLp.toLp_add]
  apply congrArg (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
  funext i
  fin_cases i <;> simp

/-- The actual count is periodic in the horizontal FCC directions. -/
theorem discreteWindowCount_fccPeriodic (ξ : ℤ → LayerType) (g : fccLattice)
    (x : Fin 3 → ℝ) (t R : ℝ) :
    discreteWindowCount ξ (windowCenterAt x t) R =
      discreteWindowCount ξ (windowCenterAt ((g : Fin 3 → ℝ) + x) t) R := by
  let e : FCCPoint ≃ FCCPoint := fccLatticeEquiv.trans
    ((Equiv.addLeft g).trans fccLatticeEquiv.symm)
  have he (p : FCCPoint) : fccLatticeEquiv (e p) = g + fccLatticeEquiv p := by
    simp [e]
  have hcenter (n : ℤ) (p : FCCPoint) :
      toEuclidean4 (sphereCenter ξ n (e p)) =
        windowCenterAt (g : Fin 3 → ℝ) 0 + toEuclidean4 (sphereCenter ξ n p) := by
    have hvec := congrArg (fun a : fccLattice ↦ (a : Fin 3 → ℝ)) (he p)
    change (fccLatticeEquiv (e p) : Fin 3 → ℝ) =
      (g : Fin 3 → ℝ) + (fccLatticeEquiv p : Fin 3 → ℝ) at hvec
    rw [fccLatticeEquiv_coords, fccLatticeEquiv_coords] at hvec
    have h0 := congrFun hvec 0
    have h1 := congrFun hvec 1
    have h2 := congrFun hvec 2
    simp at h0 h1 h2
    simp only [sphereCenter, windowCenterAt, toEuclidean4, ← WithLp.toLp_add]
    apply congrArg (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
    funext i
    fin_cases i <;> simp [h0, h1, h2, add_assoc]
  let E : (ℤ × FCCPoint) ≃ (ℤ × FCCPoint) := Equiv.prodCongr (Equiv.refl _) e
  have hm (p : ℤ × FCCPoint) : p ∈ windowIndices ξ (windowCenterAt x t) R ↔
      E p ∈ windowIndices ξ (windowCenterAt ((g : Fin 3 → ℝ) + x) t) R := by
    change dist (toEuclidean4 (sphereCenter ξ p.1 p.2)) (windowCenterAt x t) ≤ R ↔
      dist (toEuclidean4 (sphereCenter ξ p.1 (e p.2)))
        (windowCenterAt ((g : Fin 3 → ℝ) + x) t) ≤ R
    rw [hcenter, windowCenterAt_add_horizontal, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
  unfold discreteWindowCount
  apply Set.ncard_congr (fun p _ ↦ E p)
  · intro p hp
    exact (hm p).mp hp
  · intro p q _ _ hpq
    exact E.injective hpq
  · intro q hq
    exact ⟨E.symm q, (hm (E.symm q)).mpr (by simpa only [Equiv.apply_symm_apply] using hq),
      E.apply_symm_apply q⟩

end FiniteAffineJamming
