import FiniteAffineJamming.DiscreteWindow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Measurability of actual sphere counts

The stack carries the product of the discrete measurable spaces on the two
interface types. Each center uses finitely many interfaces, so window counts
are measurable even when the stack, center, and radius all vary.
-/

open Set MeasureTheory

noncomputable section

namespace FiniteAffineJamming

instance : MeasurableSpace LayerType := ⊤
instance : DiscreteMeasurableSpace LayerType := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

private instance : Countable FCCPoint :=
  Function.Injective.countable (f := fun p : FCCPoint => (p.i, p.j, p.k)) (by
    intro p q h
    rcases p with ⟨a, b, c, _⟩
    rcases q with ⟨a', b', c', _⟩
    cases h
    rfl)

/-- The actual count is measurable whenever each label's membership in the window is measurable. -/
theorem measurable_discreteWindowCount_of_membership {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → ℤ → LayerType) (y : Ω → EuclideanSpace ℝ (Fin 4)) (R : Ω → ℝ)
    (h : ∀ p : ℤ × FCCPoint, MeasurableSet {ω | p ∈ windowIndices (ξ ω) (y ω) (R ω)}) :
    Measurable (fun ω => discreteWindowCount (ξ ω) (y ω) (R ω)) :=
  measurable_ncard.comp (Measurable.of_mem fun p => measurableSet_setOfPred.mp (h p))

private theorem measurable_cumReal {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℤ → ℝ) (hf : ∀ n, Measurable fun ω => f ω n) (n : ℤ) :
    Measurable (fun ω => cumReal (f ω) n) := by
  cases n with
  | ofNat n => exact Finset.measurable_sum _ fun m _ => hf _
  | negSucc n => exact (Finset.measurable_sum _ fun m _ => hf (-(Int.ofNat m + 1))).neg

/-- Each sphere center depends measurably on the stacking sequence. -/
theorem measurable_stackCenter (n : ℤ) (p : FCCPoint) :
    Measurable (fun ξ => toEuclidean4 (sphereCenter ξ n p)) := by
  have h (cum : LayerType → ℝ) : Measurable (fun ξ : ℤ → LayerType => cumReal (fun i => cum (ξ i)) n) :=
    measurable_cumReal _ (fun i => Measurable.of_discrete.comp (measurable_pi_apply i)) n
  apply WithLp.measurable_toLp 2 _ |>.comp
  apply Measurable.of_eval
  intro i
  fin_cases i
  · simpa [toEuclidean4, sphereCenter, cumShift] using
      (h (fun t => (layerShift t).1)).const_add (fccEmbed p).1
  · simpa [toEuclidean4, sphereCenter, cumShift] using
      (h (fun t => (layerShift t).2.1)).const_add (fccEmbed p).2.1
  · simpa [toEuclidean4, sphereCenter, cumShift] using
      (h (fun t => (layerShift t).2.2)).const_add (fccEmbed p).2.2
  · simpa [toEuclidean4, sphereCenter, cumHeight] using h layerHeight

/-- Window counting is measurable jointly in the stack, window center, and radius. -/
theorem measurable_discreteWindowCount_joint {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℤ → LayerType} {y : Ω → EuclideanSpace ℝ (Fin 4)} {R : Ω → ℝ}
    (hξ : Measurable ξ) (hy : Measurable y) (hR : Measurable R) :
    Measurable (fun ω => discreteWindowCount (ξ ω) (y ω) (R ω)) := by
  apply measurable_discreteWindowCount_of_membership
  intro p
  exact measurableSet_le (((measurable_stackCenter p.1 p.2).comp hξ).dist hy) hR

end FiniteAffineJamming
