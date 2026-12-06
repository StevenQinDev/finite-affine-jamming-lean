import FiniteAffineJamming.VerticalAveraging

/-!
# Boundary error for horizontal FCC averages

Whole cells cancel for a centered observable. The rest of the integration domain
is contained in a shell of fixed thickness.
-/

open MeasureTheory
open scoped ENNReal Pointwise

noncomputable section

namespace FiniteAffineJamming

private abbrev H := Fin 3 → ℝ

/-- The horizontal Euclidean ball in the coordinate representation used by the FCC cell. -/
def horizontalBall (r : ℝ) : Set H :=
  (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r

theorem measurableSet_horizontalBall (r : ℝ) : MeasurableSet (horizontalBall r) :=
  measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable

theorem volume_horizontalBall (r : ℝ) :
    volume (horizontalBall r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  rw [horizontalBall, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall_fin_three]

private theorem volume_horizontalBall_ne_top (r : ℝ) : volume (horizontalBall r) ≠ ∞ := by
  rw [volume_horizontalBall]
  finiteness

private theorem fccCell_diameter :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ fccCell, ∀ y ∈ fccCell,
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) ≤ D := by
  have hc := fccBasis.parallelepiped.isCompact.image
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))
  obtain ⟨A, hA⟩ := hc.isBounded.exists_norm_le
  refine ⟨2 * max 0 A, by positivity, ?_⟩
  intro x hx y hy
  have hx' := hA _ ⟨x, ZSpan.fundamentalDomain_subset_parallelepiped fccBasis hx, rfl⟩
  have hy' := hA _ ⟨y, ZSpan.fundamentalDomain_subset_parallelepiped fccBasis hy, rfl⟩
  calc
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ +
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ := by
      simpa [dist_zero_right, dist_zero_left] using
        (dist_triangle (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) 0 (WithLp.toLp 2 y))
    _ ≤ 2 * max 0 A := by linarith [le_max_right 0 A]

/-- A fixed-width shell bounds the error of a centered FCC-periodic observable.
The bound is uniform over all observables with the same pointwise bound. -/
theorem horizontalBall_centered_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r C : ℝ), 0 ≤ C → ∀ (f : H → ℝ),
      Measurable f → (∀ x, ‖f x‖ ≤ C) →
      (∀ g : fccLattice, ∀ x, f ((g : H) + x) = f x) →
      (∫ x in fccCell, f x) = 0 →
      ‖∫ x in horizontalBall r, f x‖ ≤
        C * volume.real (horizontalBall r \ horizontalBall (r - D)) := by
  classical
  obtain ⟨D, hD, hdiam⟩ := fccCell_diameter
  refine ⟨D, hD, ?_⟩
  intro r C hC f hf hbound hper hzero
  let B := horizontalBall r
  let tile (g : fccLattice) : Set H := g +ᵥ fccCell
  let G : Set H := ⋃ g : fccLattice, if tile g ⊆ B then tile g else ∅
  have hGB : G ⊆ B := by
    intro x hx
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
    split at hg
    · rename_i h
      exact h hg
    · exact False.elim hg
  have hmG : MeasurableSet G := by
    apply MeasurableSet.iUnion
    intro g
    split
    · exact (measurableEmbedding_addLeft (g : H)).measurableSet_image.mpr
        (ZSpan.fundamentalDomain_measurableSet fccBasis)
    · exact MeasurableSet.empty
  have hcover (x : H) : ∃! g : fccLattice, x ∈ tile g := by
    have hu := ZSpan.exist_unique_vadd_mem_fundamentalDomain fccBasis x
    change ∃! g : fccLattice, (g : H) + x ∈ fccCell at hu
    obtain ⟨g, hg, huniq⟩ := hu
    refine ⟨-g, ⟨(g : H) + x, hg, ?_⟩, ?_⟩
    · change -(g : H) + ((g : H) + x) = x
      abel
    · intro k hk
      obtain ⟨y, hy, he⟩ := hk
      change (k : H) + y = x at he
      have hk' : ((-k : fccLattice) : H) + x ∈ fccCell := by
        rw [← he]
        simpa using hy
      simpa using congrArg Neg.neg (huniq (-k) hk')
  have hinner : horizontalBall (r - D) ⊆ G := by
    intro x hx
    obtain ⟨g, hg, _⟩ := hcover x
    have ht : tile g ⊆ B := by
      intro y hy
      obtain ⟨a, ha, he⟩ := hg
      obtain ⟨b, hb, he'⟩ := hy
      change (g : H) + a = x at he
      change (g : H) + b = y at he'
      have hd : dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 x) ≤ D := by
        rw [← he, ← he', WithLp.toLp_add, WithLp.toLp_add, dist_add_left]
        exact hdiam b hb a ha
      have hx' := Metric.mem_closedBall.mp hx
      exact Metric.mem_closedBall.mpr ((dist_triangle _ (WithLp.toLp 2 x) _).trans
        (by linarith only [hd, hx']))
    exact Set.mem_iUnion.mpr ⟨g, by simpa only [ite_eq_left ht] using hg⟩
  have hGint : ∫ x in G, f x = 0 := by
    have hD' : IsAddFundamentalDomain fccLattice fccCell volume :=
      ZSpan.isAddFundamentalDomain' fccBasis volume
    have hBG : volume G ≠ ∞ :=
      ne_top_of_le_ne_top (volume_horizontalBall_ne_top r) (measure_mono hGB)
    have hi : IntegrableOn f G volume :=
      Measure.integrableOn_of_bounded hBG hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    rw [hD'.setIntegral_eq_tsum hi]
    refine (tsum_congr fun g ↦ ?_).trans tsum_zero
    change (∫ x in G ∩ tile g, f x) = 0
    by_cases hgb : tile g ⊆ B
    · have hsub : tile g ⊆ G := fun x hx ↦
        Set.mem_iUnion.mpr ⟨g, by simpa only [ite_eq_left hgb] using hx⟩
      rw [Set.inter_eq_right.mpr hsub]
      change (∫ x in (fun y : H ↦ (g : H) + y) '' fccCell, f x) = 0
      rw [((measurePreserving_add_left volume (g : H)).setIntegral_image_emb
        (measurableEmbedding_addLeft _) f fccCell)]
      simpa only [hper] using hzero
    · suffices hempty : G ∩ tile g = ∅ by simp [hempty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx.1
      split at hk
      · rename_i hkb
        obtain ⟨j, _, hj⟩ := hcover x
        have he : k = g := (hj k hk).trans (hj g hx.2).symm
        exact hgb (he ▸ hkb)
      · exact hk
  have hBint : IntegrableOn f B volume :=
    Measure.integrableOn_of_bounded (volume_horizontalBall_ne_top r) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  rw [← integral_inter_add_sdiff hmG hBint, Set.inter_eq_right.mpr hGB, hGint, zero_add]
  have : IsFiniteMeasure (volume.restrict (B \ G)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono Set.sdiff_subset).trans_lt (volume_horizontalBall_ne_top r).lt_top⟩
  calc
    _ ≤ C * (volume.restrict (B \ G)).real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)
    _ ≤ _ := by
      rw [measureReal_restrict_apply_univ]
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (fun x hx ↦ ⟨hx.1, fun hi ↦ hx.2 (hinner hi)⟩)
          (ne_top_of_le_ne_top (volume_horizontalBall_ne_top r) (measure_mono Set.sdiff_subset))) hC

theorem volumeReal_horizontalBall (r : ℝ) :
    volume.real (horizontalBall r) = max 0 r ^ 3 * (Real.pi * 4 / 3) := by
  simp only [measureReal_def, volume_horizontalBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  by_cases h : 0 ≤ r
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero,
      max_eq_left (le_of_not_ge h)]

/-- In three dimensions the volume of a fixed-width inner shell grows at most quadratically. -/
theorem volumeReal_horizontalShell_le (r D : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    volume.real (horizontalBall r \ horizontalBall (r - D)) ≤
      (Real.pi * 4 / 3) * (3 * D * r ^ 2) := by
  have hsub : horizontalBall (r - D) ⊆ horizontalBall r := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans (by linarith))
  rw [measureReal_sdiff hsub (measurableSet_horizontalBall _) (volume_horizontalBall_ne_top r),
    volumeReal_horizontalBall, volumeReal_horizontalBall, max_eq_right hr, ← sub_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : D ≤ r
  · rw [max_eq_right (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (sq_nonneg D) (show 0 ≤ 3 * r - D by linarith)]
  · rw [max_eq_left (by linarith), zero_pow (by decide : 3 ≠ 0), sub_zero]
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 3 * D - r by linarith)]

/-- Uniform in the stack and center height, the horizontal count integral differs from
its cell average times the cross-section volume by at most a constant times radius squared. -/
theorem horizontalBall_observable_error (R : ℝ) (φ : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : ℤ → LayerType) (t r : ℝ), 0 ≤ r →
      ‖(∫ x in horizontalBall r, φ (discreteWindowCount ξ (windowCenterAt x t) R)) -
        volume.real (horizontalBall r) * verticalCellObservable ξ R φ (t - R)‖ ≤ K * r ^ 2 := by
  obtain ⟨D, hD, hcenter⟩ := horizontalBall_centered_bound
  obtain ⟨C, hC, hcount⟩ := countObservable_uniform_bound R φ
  obtain ⟨C', hC', hmean⟩ := verticalCellObservable_uniform_bound R φ
  refine ⟨(C + C') * ((Real.pi * 4 / 3) * (3 * D)), by positivity, ?_⟩
  intro ξ t r hr
  let f : H → ℝ := fun x ↦ φ (discreteWindowCount ξ (windowCenterAt x t) R)
  let m := verticalCellObservable ξ R φ (t - R)
  have hf : Measurable f := (measurable_of_countable φ).comp
    (measurable_discreteWindowCount_joint measurable_const
      (continuous_windowCenterAt t).measurable measurable_const)
  have hfb : ∀ x, ‖f x‖ ≤ C := fun x ↦ hcount ξ (windowCenterAt x t)
  have hp : m = ∫ x, f x ∂fccCellProbability := by
    unfold m verticalCellObservable
    rw [show R + (t - R) = t by ring]
  have hsub : ∀ x, ‖f x - m‖ ≤ C + C' := fun x ↦
    (norm_sub_le _ _).trans (add_le_add (hfb x) (hmean ξ (t - R)))
  have hi {s : Set H} (hs : volume s ≠ ∞) : IntegrableOn f s volume :=
    Measure.integrableOn_of_bounded hs hf.aestronglyMeasurable (Filter.Eventually.of_forall hfb)
  have hc {s : Set H} (hs : volume s ≠ ∞) :
      (∫ x in s, f x - m) = (∫ x in s, f x) - volume.real s * m := by
    rw [integral_sub (hi hs) (integrableOn_const hs), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul]
  have hcellVol : volume fccCell ≠ ∞ := by rw [volume_fccCell]; finiteness
  have hzero : (∫ x in fccCell, f x - m) = 0 := by
    rw [hc hcellVol, hp, fccCellProbability, integral_smul_measure, measureReal_def,
      volume_fccCell, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Real.sqrt 2),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]
    field_simp [sqrt_two_ne_zero]
    ring
  have he := hcenter r (C + C') (by positivity) (fun x ↦ f x - m) (hf.sub measurable_const)
    hsub (fun g x ↦ congrArg (fun n ↦ φ n - m)
      (discreteWindowCount_fccPeriodic ξ g x t R).symm) hzero
  rw [hc (volume_horizontalBall_ne_top r)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (volumeReal_horizontalShell_le r D hr hD)
    (by positivity)).trans_eq (by ring))

end FiniteAffineJamming
