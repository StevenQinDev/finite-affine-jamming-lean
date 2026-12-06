import FiniteAffineJamming.HorizontalAveraging
import FiniteAffineJamming.SliceVariance

/-!
# Slice variance uniformly inside the straddling gap

Conditionally on the distance to the first forward layer, the following gaps in a Bernoulli
suspension are still fair independent gaps. A bounded residual changes the anchored count
by at most order `R^3`, uniformly in those subsequent gaps.
-/

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace FiniteAffineJamming

/-- Horizontal mean of the window after displacing the first forward layer by `d`. -/
def residualWindowLayerSum (N : ℕ) (R d : ℝ) (ω : Hypercube N) : ℝ :=
  sectionConst * ∑ k : Fin N, ballSliceRaw R (sampleZ ω k.val + d)

theorem residualWindowLayerSum_error {R d : ℝ} (hR : 4 ≤ R) (hd : |d| ≤ 1)
    (ω : Hypercube (horizonN R)) :
    |residualWindowLayerSum (horizonN R) R d ω - windowLayerSum (horizonN R) R ω| ≤
      (15 * sectionConst) * R ^ 3 := by
  have hR0 : 0 ≤ R := by linarith
  have hN : (horizonN R : ℝ) ≤ 5 * R := by linarith [(horizonN_covers hR0).2]
  unfold residualWindowLayerSum windowLayerSum
  rw [← mul_sub, abs_mul, abs_of_pos sectionConst_pos, ← Finset.sum_sub_distrib]
  calc
    _ ≤ sectionConst * ∑ k : Fin (horizonN R),
        |ballSliceRaw R (sampleZ ω k.val + d) - ballSliceRaw R (sampleZ ω k.val)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) sectionConst_pos.le
    _ ≤ sectionConst * ∑ _k : Fin (horizonN R), (3 * R ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ sectionConst_pos.le
      apply Finset.sum_le_sum
      intro k _
      have h := ballSliceRaw_lipschitz hR0 (sampleZ ω k.val + d) (sampleZ ω k.val)
      rw [add_sub_cancel_left] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) hd)
    _ ≤ (15 * sectionConst) * R ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ ≤ sectionConst * ((5 * R) * (3 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (by positivity))
            sectionConst_pos.le
        _ = _ := by ring

/-- Uniform lower bound after conditioning on any residual phase in the origin gap. -/
theorem residualWindowLayerSum_variance_R7 :
    ∃ c R₀ : ℝ, 0 < c ∧ 4 ≤ R₀ ∧
      ∀ R, R₀ ≤ R → ∀ d, |d| ≤ 1 →
        c * R ^ 7 ≤
          bernoulliVar (horizonN R) (residualWindowLayerSum (horizonN R) R d) := by
  obtain ⟨c, R₀, hc, hR₀, hmain⟩ := super_volumetric_variance_R7
  let K := (15 * sectionConst) ^ 2
  refine ⟨c / 4, max R₀ (4 * K / c), by positivity, hR₀.trans (le_max_left _ _), ?_⟩
  intro R hR d hd
  have hRa : R₀ ≤ R := (le_max_left _ _).trans hR
  have hRb : 4 ≤ R := hR₀.trans hRa
  have hR0 : 0 ≤ R := by linarith
  have hconst := sectionConst_pos
  let N := horizonN R
  let A := windowLayerSum N R
  let S := residualWindowLayerSum N R d
  let E := fun ω ↦ S ω - A ω
  have hE : bernoulliMean N (fun ω ↦ E ω ^ 2) ≤ K * R ^ 6 := by
    rw [← bernoulliMean_const N (K * R ^ 6)]
    apply bernoulliMean_mono
    intro ω
    calc
      _ ≤ ((15 * sectionConst) * R ^ 3) ^ 2 := by
        rw [← sq_abs (E ω)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
          (residualWindowLayerSum_error hRb hd ω)
      _ = _ := by dsimp [K]; ring
  have hV := var_add_perturbation_ge N A E
  have heq : (fun ω ↦ A ω + E ω) = S := by ext; dsimp [E]; ring
  rw [heq] at hV
  have hconsume : K * R ^ 6 ≤ (c / 4) * R ^ 7 := by
    have ht := (div_le_iff₀ hc).mp ((le_max_right R₀ (4 * K / c)).trans hR)
    have hk : K ≤ (c / 4) * R := by linarith
    calc
      _ ≤ ((c / 4) * R) * R ^ 6 := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  change c / 4 * R ^ 7 ≤ bernoulliVar N S
  linarith [hmain R hRa]

/-- The same uniform lower bound holds about any reference mean, so mixing residual phases
and length-biased origin gaps cannot remove the variance lower bound. -/
theorem bernoulliVar_le_centeredMean (N : ℕ) (X : Hypercube N → ℝ) (m : ℝ) :
    bernoulliVar N X ≤ bernoulliMean N (fun ω ↦ (X ω - m) ^ 2) := by
  have hh : (fun ω ↦ (X ω - m) ^ 2) =
      (fun ω ↦ X ω ^ 2 + (-2 * m) * X ω + m ^ 2) := by ext; ring
  rw [hh, bernoulliMean_add, bernoulliMean_add, bernoulliMean_mul_const,
    bernoulliMean_const, bernoulliVar_eq_mean_sq_sub]
  nlinarith [sq_nonneg (bernoulliMean N X - m)]

/-- Interpret a fair bit as the gap type of the corresponding renewal. -/
def layerTypeOfBit (b : Bool) : LayerType := if b then .T else .O

theorem sampleGap_eq_layerHeight {N : ℕ} (ω : Hypercube N) (k : Fin N) :
    sampleGap k ω = layerHeight (layerTypeOfBit (ω k)) := by
  unfold sampleGap meanGap halfDiffGap rademacher layerTypeOfBit
  cases ω k <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring

theorem cumHeight_eq_sampleZ {N : ℕ} (ω : Hypercube N) (ξ : ℤ → LayerType)
    (hξ : ∀ k : Fin N, ξ (k.val : ℤ) = layerTypeOfBit (ω k))
    (k : ℕ) (hk : k ≤ N) : cumHeight ξ (k : ℤ) = sampleZ ω k := by
  induction k with
  | zero => simp [cumHeight, cumReal_zero, sampleZ_zero]
  | succ k ih =>
    let j : Fin N := ⟨k, by omega⟩
    have hj := sampleZ_succ ω j
    change sampleZ ω (k + 1) = sampleZ ω k + sampleGap j ω at hj
    rw [Nat.cast_succ, cumHeight_succ, ih (by omega), hj, sampleGap_eq_layerHeight]
    exact congrArg (fun t ↦ sampleZ ω k + layerHeight t) (hξ j)

private theorem ballSliceRaw_eq_zero_of_nonpos {R z : ℝ} (hR : 0 ≤ R) (hz : z ≤ 0) :
    ballSliceRaw R z = 0 := by
  have hs : R ^ 2 ≤ (R - z) ^ 2 :=
    (sq_le_sq₀ hR (by linarith)).mpr (by linarith)
  have hsq : (R - z) ^ 2 = (z - R) ^ 2 := by ring
  rw [hsq] at hs
  simp [ballSliceRaw, max_eq_left (sub_nonpos.mpr hs)]

/-- The finite residual-phase sum is the exact horizontal average of the actual count.
Layer zero is the first forward layer, the lower window tip is at height `-d`, and
the preceding gap contains that tip. Later and earlier gaps are immaterial. -/
theorem normalized_count_eq_residualWindowLayerSum (ξ : ℤ → LayerType) {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hdGap : d ≤ layerHeight (ξ (-1)))
    (ω : Hypercube (horizonN R))
    (hξ : ∀ k : Fin (horizonN R), ξ (k.val : ℤ) = layerTypeOfBit (ω k)) :
    ENNReal.ofReal (Real.sqrt 2) *
        (∫⁻ x in fccCell, (discreteWindowCount ξ (windowCenterAt x (R - d)) R : ℝ≥0∞)) =
      ENNReal.ofReal (residualWindowLayerSum (horizonN R) R d ω) := by
  let N := horizonN R
  let e : Fin N ↪ ℤ := ⟨fun k ↦ (k.val : ℤ), fun a b hab ↦ Fin.ext (by
    change (a.val : ℤ) = (b.val : ℤ) at hab
    exact_mod_cast hab)⟩
  let S := (Finset.univ : Finset (Fin N)).map e
  have hprev := cumHeight_neg_one ξ
  have htail : ∀ n : ℤ, n ∉ S → ballSliceRaw R (cumHeight ξ n + d) = 0 := by
    intro n hn
    by_cases hneg : n < 0
    · apply ballSliceRaw_eq_zero_of_nonpos hR
      have hh := (cumHeight_strictMono ξ).monotone (show n ≤ -1 by omega)
      linarith
    · have hN : (N : ℤ) ≤ n := by
        by_contra hlt
        have hnat : n.toNat < N := by omega
        exact hn (Finset.mem_map.mpr ⟨⟨n.toNat, hnat⟩, Finset.mem_univ _,
          Int.toNat_of_nonneg (le_of_not_gt hneg)⟩)
      apply ballSliceRaw_eq_zero_of_ge_two_mul hR
      have ha := (horizonN_covers hR).1
      have hb := sampleZ_ge_mul_hO ω (le_refl N)
      have hm := (cumHeight_strictMono ξ).monotone hN
      rw [cumHeight_eq_sampleZ ω ξ hξ N (le_refl N)] at hm
      linarith
  rw [normalized_lintegral_discreteWindowCount_fccCell ξ _ hR]
  simp_rw [show ∀ a : ℝ, a - (R - d) + R = a + d from fun a ↦ by ring]
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_map, residualWindowLayerSum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro k _
      change ENNReal.ofReal (sectionConst * ballSliceRaw R (cumHeight ξ (k.val : ℤ) + d)) = _
      rw [cumHeight_eq_sampleZ ω ξ hξ k.val k.isLt.le]
    · intro k _
      have hp := sectionConst_pos
      unfold ballSliceRaw
      positivity
  · intro n hn
    simp [htail n hn]

/-- The centered second moment under the finite marginal of the Bernoulli roof law.
Each origin gap type receives weight proportional to its length, and the residual
is uniform in that gap. The subsequent horizon of bits is fair and independent. -/
def roofSliceCenteredSecondMoment (R m : ℝ) : ℝ :=
  ((∫ d in 0..layerHeight .T, bernoulliMean (horizonN R)
      (fun ω ↦ (residualWindowLayerSum (horizonN R) R d ω - m) ^ 2)) +
   (∫ d in 0..layerHeight .O, bernoulliMean (horizonN R)
      (fun ω ↦ (residualWindowLayerSum (horizonN R) R d ω - m) ^ 2))) /
        (2 * meanGap)

theorem continuous_residualWindowLayerSum (N : ℕ) (R : ℝ) (ω : Hypercube N) :
    Continuous (fun d ↦ residualWindowLayerSum N R d ω) := by
  unfold residualWindowLayerSum
  apply continuous_const.mul
  exact continuous_finsetSum (f := fun (k : Fin N) (d : ℝ) ↦
    ballSliceRaw R (sampleZ ω k.val + d)) Finset.univ (fun k _ ↦ by
      unfold ballSliceRaw
      fun_prop)

/-- The order-`R^7` lower bound survives the length bias and the uniform residual
in the origin gap, and holds for any reference center. -/
theorem roofSliceCenteredSecondMoment_ge_R7 :
    ∃ c R₀ : ℝ, 0 < c ∧ 4 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ m,
      c * R ^ 7 ≤ roofSliceCenteredSecondMoment R m := by
  obtain ⟨c, R₀, hc, hR₀, hvar⟩ := residualWindowLayerSum_variance_R7
  refine ⟨c, R₀, hc, hR₀, ?_⟩
  intro R hR m
  let N := horizonN R
  let f (d : ℝ) := bernoulliMean N (fun ω ↦ (residualWindowLayerSum N R d ω - m) ^ 2)
  have hf : Continuous f := by
    unfold f bernoulliMean
    apply Continuous.div_const
    apply continuous_finsetSum
    intro ω _
    exact ((continuous_residualWindowLayerSum N R ω).sub continuous_const).pow 2
  have hbound (t : LayerType) :
      layerHeight t * (c * R ^ 7) ≤ ∫ d in 0..layerHeight t, f d := by
    have ht := (layerHeight_pos t).le
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht
      (continuous_const.intervalIntegrable 0 (layerHeight t) :
        IntervalIntegrable (fun _ : ℝ ↦ c * R ^ 7) volume 0 (layerHeight t))
      (hf.intervalIntegrable 0 (layerHeight t)) (fun d hd ↦ by
        have hd' : |d| ≤ 1 := by rw [abs_of_nonneg hd.1]; exact hd.2.trans (layerHeight_le_one t)
        exact (hvar R hR d hd').trans (bernoulliVar_le_centeredMean N _ m))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi
  have hμ := meanGap_pos
  unfold roofSliceCenteredSecondMoment
  change c * R ^ 7 ≤
    ((∫ d in 0..layerHeight .T, f d) + (∫ d in 0..layerHeight .O, f d)) / (2 * meanGap)
  apply (le_div_iff₀ (by positivity : 0 < 2 * meanGap)).2
  calc
    _ = layerHeight .T * (c * R ^ 7) + layerHeight .O * (c * R ^ 7) := by
      unfold meanGap
      ring
    _ ≤ _ := add_le_add (hbound .T) (hbound .O)

end FiniteAffineJamming
