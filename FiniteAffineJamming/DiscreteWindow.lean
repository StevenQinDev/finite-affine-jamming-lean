import FiniteAffineJamming.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete window counts for the 4D stack

These counts use actual sphere centers. They are the observable whose spatial variance must be
compared with the continuous slice sum in `NonHyperuniformity.lean`.
-/

noncomputable section

namespace FiniteAffineJamming

/-- Identify the tuple coordinates used by the contact computations with Euclidean space. -/
def toEuclidean4 (x : Vec4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.1, x.2.1, x.2.2.1, x.2.2.2]

theorem toEuclidean4_dist_sq (x y : Vec4) :
    dist (toEuclidean4 x) (toEuclidean4 y) ^ 2 = distSq4 x y := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
  simp [toEuclidean4, distSq4, Real.dist_eq, sq_abs]

/-- Distinct indices are at distance at least one, in the Euclidean metric. -/
theorem euclidean_center_separation (ξ : ℤ → LayerType)
    {p q : ℤ × FCCPoint} (hpq : p ≠ q) :
    1 ≤ dist (toEuclidean4 (sphereCenter ξ p.1 p.2))
      (toEuclidean4 (sphereCenter ξ q.1 q.2)) := by
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).mp
  simpa only [one_pow, toEuclidean4_dist_sq] using pairwise_non_overlapping ξ hpq

/-- The actual indices whose centers are in a Euclidean closed ball. -/
def windowIndices (ξ : ℤ → LayerType) (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) :
    Set (ℤ × FCCPoint) :=
  {p | toEuclidean4 (sphereCenter ξ p.1 p.2) ∈ Metric.closedBall y R}

private theorem windowIndices_embeds_in_cover (ξ : ℤ → LayerType)
    (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) {t : Set (EuclideanSpace ℝ (Fin 4))}
    (hcover : Metric.closedBall 0 R ⊆ ⋃ z ∈ t, Metric.ball z (1 / 3 : ℝ)) :
    Nonempty (windowIndices ξ y R ↪ t) := by
  let center (p : windowIndices ξ y R) := toEuclidean4 (sphereCenter ξ p.val.1 p.val.2) - y
  have hnear (p : windowIndices ξ y R) : ∃ z : t, dist (center p) z.val < 1 / 3 := by
    have hp0 : center p ∈ Metric.closedBall 0 R := by
      have hp := Metric.mem_closedBall.mp p.property
      exact Metric.mem_closedBall.mpr (by simpa only [center, dist_zero_right, ← dist_eq_norm] using hp)
    have hp := hcover hp0
    simp only [Set.mem_iUnion, Metric.mem_ball] at hp
    obtain ⟨z, hzt, hz⟩ := hp
    exact ⟨⟨z, hzt⟩, hz⟩
  let f (p : windowIndices ξ y R) : t := (hnear p).choose
  have hf : Function.Injective f := by
    intro p q heq
    by_contra hne
    have hpq : p.val ≠ q.val := fun h ↦ hne (Subtype.ext h)
    have hd : 1 ≤ dist (center p) (center q) := by
      unfold center
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact euclidean_center_separation ξ hpq
    have hp := (hnear p).choose_spec
    have hq := (hnear q).choose_spec
    change dist (center p) (f p).val < 1 / 3 at hp
    change dist (center q) (f q).val < 1 / 3 at hq
    rw [← heq] at hq
    have htri := dist_triangle (center p) (f p).val (center q)
    rw [dist_comm (f p).val (center q)] at htri
    have hlt : dist (center p) (center q) < 1 := by linarith
    exact (not_lt_of_ge hd) hlt
  exact ⟨⟨f, hf⟩⟩

theorem windowIndices_finite (ξ : ℤ → LayerType) (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) :
    (windowIndices ξ y R).Finite := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := R)).totallyBounded
      (1 / 3 : ℝ) (by norm_num)
  obtain ⟨f⟩ := windowIndices_embeds_in_cover ξ y R hcover
  let : Finite t := Set.finite_coe_iff.mpr ht
  exact Set.finite_coe_iff.mp (Finite.of_injective f f.injective)

/-- Number of distinct sphere centers in the closed window. Nonoverlap makes the labels injective. -/
def discreteWindowCount (ξ : ℤ → LayerType) (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) : ℕ :=
  (windowIndices ξ y R).ncard

/-- For each fixed radius, the unit separation gives one bound on the count for every
choice of window center and every stack. -/
theorem discreteWindowCount_uniformly_bounded (R : ℝ) :
    ∃ M : ℕ, ∀ (ξ : ℤ → LayerType) (y : EuclideanSpace ℝ (Fin 4)),
      discreteWindowCount ξ y R ≤ M := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := R)).totallyBounded
      (1 / 3 : ℝ) (by norm_num)
  let : Finite t := Set.finite_coe_iff.mpr ht
  refine ⟨Nat.card t, fun ξ y ↦ ?_⟩
  obtain ⟨f⟩ := windowIndices_embeds_in_cover ξ y R hcover
  change Nat.card (windowIndices ξ y R) ≤ Nat.card t
  exact Nat.card_le_card_of_injective f f.injective

end FiniteAffineJamming
