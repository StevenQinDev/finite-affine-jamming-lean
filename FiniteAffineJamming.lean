import FiniteAffineJamming.ObservationBall
import FiniteAffineJamming.FiniteRearrangement

/-! Public statement for the finite-region affine exterior convention. -/

noncomputable section

namespace FiniteAffineJamming
open Filter
open scoped Topology Matrix

/-- FCC basis coordinates label each FCC point exactly once. -/
theorem basisLabel_bijective : Function.Bijective hidxToFCC :=
  ⟨Function.LeftInverse.injective hidxToFCC_left_inv,
   Function.RightInverse.surjective hidxToFCC_right_inv⟩

/-- The rigidity and ball-count coordinates give the same physical center. -/
theorem centerByBasis_eq_sphereCenter (ξ : ℤ → LayerType) (n : ℤ) (m : HIdx) :
    centerByBasis ξ n m = sphereCenter ξ n (hidxToFCC m) := rfl

/-- The rigidity coordinate tuple agrees entrywise with `toEuclidean4`. -/
theorem vec4Coordinates_eq_toEuclidean4 (x : Vec4) (i : Fin 4) :
    vec4Coordinates x i = toEuclidean4 x i := rfl

/-- Local isolation modulo rigid motion for each fixed finite set of free
centers. The basis labels used here parametrize the same centers as
`sphereCenter` via the inverse maps `hidxToFCC` and `fccToHIdx`. A common translation has been subtracted from all positions. -/
def StrictlyJammed (ξ : ℤ → LayerType) : Prop :=
  ∀ S : Finset StackLabel, ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0),
    |y.1.det| ≤ 1 → CompactAffineNonoverlap ξ y →
      y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 ∧ y.2 = 0

/-- Saturation, finite-region affine local isolation and a super-volumetric
spatial variance lower bound for the same fixed T/O word. -/
theorem exists_strictlyJammed_saturated_nonhyperuniform :
    ∃ (ξ : ℤ → LayerType) (V : ℝ → ℝ) (c R₀ : ℝ),
      (∀ p q : ℤ × FCCPoint, p ≠ q →
        1 ≤ dist (toEuclidean4 (sphereCenter ξ p.1 p.2))
          (toEuclidean4 (sphereCenter ξ q.1 q.2))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), ∃ n p,
        dist x (toEuclidean4 (sphereCenter ξ n p)) ^ 2 ≤ 21 / 32) ∧
      StrictlyJammed ξ ∧
      0 < c ∧ 4 ≤ R₀ ∧
      (∀ R, Tendsto (observationBallVariance ξ R) atTop (𝓝 (V R))) ∧
      (∀ R ≥ R₀, c * R ^ 7 ≤ V R) ∧
      Tendsto (fun R ↦ V R / R ^ 4) atTop atTop := by
  obtain ⟨ξ, _, V, c, R₀, hc, hR, hlim, hvar, hdiv⟩ := exists_stack_spatial_count_variance
  refine ⟨ξ, V, c, R₀, fun _ _ h => euclidean_center_separation ξ h, ?_,
    ?_, hc, hR, fun R => (hlim R).2.2, hvar, hdiv⟩
  · intro x
    let v : Vec4 := (x 0, x 1, x 2, x 3)
    have hx : toEuclidean4 v = x := by
      ext i
      fin_cases i <;> rfl
    obtain ⟨n, p, hp⟩ := strictly_saturated ξ v
    exact ⟨n, p, by rwa [← hx, toEuclidean4_dist_sq]⟩
  · intro S
    filter_upwards [compactAffine_local_jamming ξ S] with y hy
    exact fun hdet => hy ((le_abs_self _).trans hdet)

end FiniteAffineJamming

/-- info: 'FiniteAffineJamming.exists_strictlyJammed_saturated_nonhyperuniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteAffineJamming.exists_strictlyJammed_saturated_nonhyperuniform
