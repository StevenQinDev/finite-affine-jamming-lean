import FiniteAffineJamming.ResidualVariance

/-!
# Finite dependence of actual slab counts

For a window whose lower tip is in the preceding slab, only the straddling mark and a
deterministically bounded forward word can influence the count. Endpoint tangencies are
included in the actual closed-ball count.
-/

noncomputable section

namespace FiniteAffineJamming

private theorem horizonN_strict (R : ℝ) :
    2 * R < (horizonN R : ℝ) * layerHeight .O := by
  have hO := layerHeight_pos .O
  have h := (div_lt_iff₀ hO).mp (Nat.lt_floor_add_one (2 * R / layerHeight .O))
  unfold horizonN
  push_cast
  linarith

private theorem vertical_dist_le_of_mem {ξ : ℤ → LayerType}
    {x : Fin 3 → ℝ} {t R : ℝ} {n : ℤ} {p : FCCPoint}
    (hp : (n,p) ∈ windowIndices ξ (windowCenterAt x t) R) :
    |cumHeight ξ n - t| ≤ R := by
  have hdist := Metric.mem_closedBall.mp hp
  have hR := dist_nonneg.trans hdist
  have hsq := (sq_le_sq₀ dist_nonneg hR).mpr hdist
  rw [windowCenterAt, toEuclidean4_dist_sq] at hsq
  simp only [distSq4, sphereCenter] at hsq
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  nlinarith only [hsq, sq_nonneg ((fccEmbed p).1 + (cumShift ξ n).1 - x 0),
    sq_nonneg ((fccEmbed p).2.1 + (cumShift ξ n).2.1 - x 1),
    sq_nonneg ((fccEmbed p).2.2 + (cumShift ξ n).2.2 - x 2)]

private theorem slab_layer_bounds (ξ : ℤ → LayerType) {x : Fin 3 → ℝ}
    {R d : ℝ} (hd : 0 ≤ d) (hgap : d ≤ layerHeight (ξ (-1))) {n : ℤ} {p : FCCPoint}
    (hp : (n,p) ∈ windowIndices ξ (windowCenterAt x (R - d)) R) :
    -1 ≤ n ∧ n < (horizonN R : ℤ) := by
  have hdist := abs_le.mp (vertical_dist_le_of_mem hp)
  have hprev := cumHeight_neg_one ξ
  constructor
  · by_contra! h
    have hc := cumHeight_strictMono ξ h
    linarith [hdist.1]
  · by_contra! h
    have hc := (cumHeight_strictMono ξ).monotone h
    have hl := cumHeight_pos_nat_ge ξ (horizonN R)
    have hh := horizonN_strict R
    change (horizonN R : ℝ) * layerHeight .O ≤ _ at hl
    linarith [hdist.2]

private theorem cumReal_congr_on_block (a b : ℤ → ℝ) (N : ℕ)
    (h : ∀ i : ℤ, -1 ≤ i → i < (N : ℤ) → a i = b i)
    (n : ℤ) (hn₁ : -1 ≤ n) (hn₂ : n < (N : ℤ)) :
    cumReal a n = cumReal b n := by
  cases n with
  | ofNat n =>
    simp only [cumReal]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change (n : ℤ) < (N : ℤ) at hn₂
    change a (i : ℤ) = b (i : ℤ)
    apply h <;> omega
  | negSucc n =>
    have hn : n = 0 := by omega
    subst n
    have hh := h (-1) le_rfl (by omega)
    simp [cumReal, hh]

private theorem same_sphereCenter_on_block (ξ η : ℤ → LayerType) (N : ℕ)
    (h : ∀ i : ℤ, -1 ≤ i → i < (N : ℤ) → ξ i = η i)
    (n : ℤ) (hn₁ : -1 ≤ n) (hn₂ : n < (N : ℤ)) (p : FCCPoint) :
    sphereCenter ξ n p = sphereCenter η n p := by
  have hsum (f : LayerType → ℝ) :
      cumReal (fun i ↦ f (ξ i)) n = cumReal (fun i ↦ f (η i)) n :=
    cumReal_congr_on_block _ _ N (fun i h₁ h₂ ↦ congrArg f (h i h₁ h₂)) n hn₁ hn₂
  simp only [sphereCenter, cumShift, cumHeight, hsum layerHeight,
    hsum (fun t ↦ (layerShift t).1), hsum (fun t ↦ (layerShift t).2.1),
    hsum (fun t ↦ (layerShift t).2.2)]

/-- The closed-ball count in a slab chart only depends on the mark immediately before
the first forward layer and the first `horizonN R` marks from that layer onward. -/
theorem discreteWindowCount_eq_of_slabWord (ξ η : ℤ → LayerType) {R d : ℝ}
    (hd : 0 ≤ d) (hg : d ≤ layerHeight (ξ (-1)))
    (h : ∀ i : ℤ, -1 ≤ i → i < (horizonN R : ℤ) → ξ i = η i) (x : Fin 3 → ℝ) :
    discreteWindowCount ξ (windowCenterAt x (R - d)) R =
      discreteWindowCount η (windowCenterAt x (R - d)) R := by
  have hn : (-1 : ℤ) < (horizonN R : ℤ) := by omega
  have hg' : d ≤ layerHeight (η (-1)) := by rwa [← h (-1) le_rfl hn]
  apply congrArg Set.ncard
  ext p
  rcases p with ⟨n,p⟩
  constructor <;> intro hm
  · obtain ⟨hlo, hhi⟩ := slab_layer_bounds ξ hd hg hm
    have he := same_sphereCenter_on_block ξ η _ h n hlo hhi p
    simpa only [windowIndices, Set.mem_ofPred_eq, he] using hm
  · obtain ⟨hlo, hhi⟩ := slab_layer_bounds η hd hg' hm
    have he := same_sphereCenter_on_block ξ η _ h n hlo hhi p
    simpa only [windowIndices, Set.mem_ofPred_eq, ← he] using hm

end FiniteAffineJamming
