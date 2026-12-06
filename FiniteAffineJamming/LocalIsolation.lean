import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# From first-order rigidity to local isolation

The periodic packing proof uses this compactness step after the rotation and translation
freedoms have been removed. The space of the remaining deformation parameters is proper
because it is finite dimensional.
-/

open Filter Set
open scoped Topology

namespace FiniteAffineJamming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private theorem exists_unit_posTangent_of_close_points {s : Set E}
    (h : ∀ ε > (0 : ℝ), ∃ x ∈ s, x ≠ 0 ∧ ‖x‖ < ε) :
    ∃ v ∈ posTangentConeAt s (0 : E), ‖v‖ = 1 := by
  obtain ⟨u, _, hu₀, hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose d hds hd_ne hd_bound using fun n : ℕ ↦ h (u n) (hu₀ n)
  have hd₀ : Tendsto d atTop (𝓝 0) := squeeze_zero_norm (fun n ↦ (hd_bound n).le) hu
  let c (n : ℕ) : NNReal := ⟨‖d n‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
  have hunit (n : ℕ) : ‖c n • d n‖ = 1 := by
    rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (c n).coe_nonneg]
    change ‖d n‖⁻¹ * ‖d n‖ = 1
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hd_ne n))
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq
      (fun n ↦ Metric.mem_sphere.mpr (by simpa only [dist_zero_right] using hunit n))
  refine ⟨v, ?_, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
  apply mem_tangentConeAt_of_seq atTop (c ∘ φ) (d ∘ φ)
  · exact hd₀.comp hφ.tendsto_atTop
  · exact Filter.Eventually.of_forall fun n ↦ by
      simpa only [zero_add, Function.comp_apply] using hds (φ n)
  · exact hlim

/-- If the linearized inequalities have only the zero solution, then the origin is isolated
among configurations satisfying the nonlinear inequalities. This excludes continuous flexes
even when the derivative of the path at the origin is zero. -/
theorem local_isolation_of_first_order_rigidity {ι : Type*}
    (g : ι → E → ℝ) (L : ι → E →L[ℝ] ℝ)
    (hzero : ∀ i, g i 0 = 0) (hderiv : ∀ i, HasFDerivAt (g i) (L i) 0)
    (hrigid : ∀ v, (∀ i, 0 ≤ L i v) → v = 0) :
    ∃ ε > (0 : ℝ), ∀ x, ‖x‖ < ε → (∀ i, 0 ≤ g i x) → x = 0 := by
  by_contra! h
  let s : Set E := {x | ∀ i, 0 ≤ g i x}
  have hclose (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ s, x ≠ 0 ∧ ‖x‖ < ε := by
    obtain ⟨x, hx, hg, hne⟩ := h ε hε
    exact ⟨x, hg, hne, hx⟩
  obtain ⟨v, hv, hvnorm⟩ := exists_unit_posTangent_of_close_points hclose
  have hvzero : v = 0 := hrigid v fun i ↦ by
    have hmin : IsMinOn (g i) s 0 := by
      intro x hx
      rw [hzero i]
      exact hx i
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (hderiv i).hasFDerivWithinAt hv
  simp [hvzero] at hvnorm

end FiniteAffineJamming
