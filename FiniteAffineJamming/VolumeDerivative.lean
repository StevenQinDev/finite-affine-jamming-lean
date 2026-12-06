import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linearization of cell volume

For a finite real matrix of continuous linear strain coordinates, the derivative of
the relative cell volume at zero strain is the trace.
-/

open scoped BigOperators
open ContinuousLinearMap

namespace FiniteAffineJamming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_det_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → E →L[ℝ] ℝ) :
    HasFDerivAt (fun x => Matrix.det (1 + Matrix.of (fun i j => A i j x)))
      (∑ i, A i i) (0 : E) := by
  let B (x : E) : Matrix ι ι ℝ := 1 + Matrix.of (fun i j => A i j x)
  change HasFDerivAt (fun x => (B x).det) _ _
  have hB : B 0 = 1 := by ext i j; simp [B]
  have hperm (σ : Equiv.Perm ι) :
      HasFDerivAt (fun x => ∏ i, B x (σ i) i)
        (∑ i, (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℝ) (σ j) j) • A (σ i) i) 0 := by
    have hentries : HasFDerivAt (fun x i => B x (σ i) i)
        (ContinuousLinearMap.pi fun i => A (σ i) i) 0 := by
      apply hasFDerivAt_pi.mpr
      intro i
      simpa only [B, Matrix.add_apply, Matrix.of_apply, ContinuousLinearMap.pi_apply] using
        (A (σ i) i).hasFDerivAt.const_add ((1 : Matrix ι ι ℝ) (σ i) i)
    have h := (hasFDerivAt_finsetProd (𝕜 := ℝ) (u := (Finset.univ : Finset ι))
        (x := fun i => B 0 (σ i) i)).comp 0 hentries
    apply h.congr_fderiv
    ext x
    simp [hB]
  have hvanish (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
      (∑ i, (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℝ) (σ j) j) • A (σ i) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hj : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hf
      apply hσ
      ext j
      change σ j = j
      by_cases hji : j = i
      · subst j
        by_contra hne
        exact hne (σ.injective (hf (σ i) hne))
      · exact hf j hji
    obtain ⟨j, hji, hjσ⟩ := hj
    have hp : (∏ k ∈ Finset.univ.erase i, (1 : Matrix ι ι ℝ) (σ k) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (Matrix.one_apply_ne hjσ)
    rw [hp, zero_smul]
  simp_rw [Matrix.det_apply']
  apply (HasFDerivAt.fun_sum (fun σ (_ : σ ∈ Finset.univ) => (hperm σ).const_mul _)).congr_fderiv
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [Equiv.Perm.one_apply, Matrix.one_apply]
  · intro σ _ hσ
    rw [hvanish σ hσ, smul_zero]
  · simp

end FiniteAffineJamming
