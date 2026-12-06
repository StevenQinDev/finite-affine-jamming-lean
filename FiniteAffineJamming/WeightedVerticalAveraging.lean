import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted vertical averages in large observation balls

Bilateral convergence of the unweighted vertical mean implies convergence against the
rescaled four-dimensional ball profile, even after a fixed translation of the observable.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace FiniteAffineJamming

private theorem intervalIntegrable_of_measurable_of_bound {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, uIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

private theorem tendsto_scaled_zero_primitive (F : ℝ → ℝ)
    (hpos : Tendsto (fun t ↦ F t / t) atTop (𝓝 0))
    (hneg : Tendsto (fun t ↦ F t / t) atBot (𝓝 0)) (s u : ℝ) :
    Tendsto (fun A : ℝ ↦ F (A * u + s) / A) atTop (𝓝 0) := by
  have hconst (c : ℝ) : Tendsto (fun A : ℝ ↦ c / A) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  by_cases hu : u = 0
  · simpa [hu] using hconst (F s)
  have ⟨hF, hne⟩ :
      Tendsto (fun A : ℝ ↦ F (A * u + s) / (A * u + s)) atTop (𝓝 0) ∧
        ∀ᶠ A : ℝ in atTop, A * u + s ≠ 0 := by
    rcases lt_or_gt_of_ne hu with hu | hu
    · have h := tendsto_atBot_add_const_right atTop s (tendsto_id.atTop_mul_const_of_neg hu)
      exact ⟨hneg.comp h, h.eventually ((eventually_lt_atBot 0).mono fun _ ht ↦ ht.ne)⟩
    · have h := tendsto_atTop_add_const_right atTop s (tendsto_id.atTop_mul_const hu)
      exact ⟨hpos.comp h, h.eventually ((eventually_gt_atTop 0).mono fun _ ht ↦ ht.ne')⟩
  have hratio := (tendsto_const_nhds (x := u)).add (hconst s)
  have hlim := hF.mul hratio
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hne, eventually_gt_atTop (0 : ℝ)] with A hA hA0
  field_simp [hA, hA0.ne']

/-- If a bounded measurable observable has the same Cesàro mean on both half axes,
then its rescaled, translated integral against any continuously differentiable weight
converges to the mean times the integral of the weight on `[-1,1]`. -/
theorem tendsto_weighted_vertical_average {f : ℝ → ℝ} {L C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hpos : Tendsto (fun t : ℝ ↦ (∫ z in 0..t, f z) / t) atTop (𝓝 L))
    (hneg : Tendsto (fun t : ℝ ↦ (∫ z in -t..0, f z) / t) atTop (𝓝 L))
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (s : ℝ) :
    Tendsto (fun A : ℝ ↦ ∫ u in (-1 : ℝ)..1, w u * f (A * u + s)) atTop
      (𝓝 (L * ∫ u in (-1 : ℝ)..1, w u)) := by
  let g (x : ℝ) := f x - L
  let D := C + ‖L‖
  have hg : Measurable g := hf.sub measurable_const
  have hD (x : ℝ) : ‖g x‖ ≤ D := (norm_sub_le _ _).trans (add_le_add_left (hC x) _)
  have hi := intervalIntegrable_of_measurable_of_bound hg hD
  have hfi := intervalIntegrable_of_measurable_of_bound hf hC
  let F (t : ℝ) := ∫ z in 0..t, g z
  have hcenter_eq (t : ℝ) (ht : t ≠ 0) :
      F t / t = (∫ z in 0..t, f z) / t - L := by
    change (∫ z in 0..t, f z - L) / t = _
    rw [intervalIntegral.integral_sub (hfi 0 t) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hFpos : Tendsto (fun t : ℝ ↦ F t / t) atTop (𝓝 0) := by
    have h := hpos.sub (tendsto_const_nhds (x := L))
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hcenter_eq t ht.ne').symm
  have hFneg : Tendsto (fun t : ℝ ↦ F t / t) atBot (𝓝 0) := by
    have h := (hneg.sub (tendsto_const_nhds (x := L))).comp
      (tendsto_neg_atBot_atTop : Tendsto (fun t : ℝ ↦ -t) atBot atTop)
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    change (∫ z in -(-t)..0, f z) / -t - L = F t / t
    rw [neg_neg, hcenter_eq t ht.ne, intervalIntegral.integral_symm t 0, neg_div, div_neg]
  let G (A u : ℝ) := g (A * u + s)
  let P (A u : ℝ) := ∫ v in 0..u, G A v
  have hGi (A a b : ℝ) : IntervalIntegrable (G A) volume a b :=
    intervalIntegrable_of_measurable_of_bound
      (hg.comp ((measurable_const.mul measurable_id).add measurable_const)) (fun _ ↦ hD _) a b
  -- After the affine change of variables, the primitive is a difference of two scaled values.
  have hP (u : ℝ) : Tendsto (fun A : ℝ ↦ P A u) atTop (𝓝 0) := by
    have h := (tendsto_scaled_zero_primitive F hFpos hFneg s u).sub
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun A : ℝ ↦ F s / A) atTop (𝓝 0))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    change F (A * u + s) / A - F s / A = ∫ v in 0..u, g (A * v + s)
    rw [intervalIntegral.integral_comp_mul_add g hA.ne', mul_zero, zero_add,
      smul_eq_mul, ← sub_div]
    dsimp only [F]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (A * u + s))
    rw [← hadd, add_sub_cancel_left, div_eq_mul_inv, mul_comm]
  have hPac (A : ℝ) : AbsolutelyContinuousOnInterval (P A) (-1) 1 :=
    (hGi A (-1) 1).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by norm_num [uIcc_of_le])
  have hPc (A : ℝ) : ContinuousOn (P A) (uIcc (-1) 1) := (hPac A).continuousOn
  have hbound (A u : ℝ) (hu : u ∈ uIoc (-1 : ℝ) 1) : ‖P A u‖ ≤ D := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := G A) (a := 0) (b := u) (fun x _ ↦ hD (A * x + s))
    have hu' : |u| ≤ 1 := by
      rw [uIoc_of_le (by norm_num)] at hu
      exact abs_le.mpr ⟨hu.1.le, hu.2⟩
    rw [sub_zero] at he
    exact he.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hD 0)) hu')
  have hInt : Tendsto (fun A : ℝ ↦ ∫ u in (-1 : ℝ)..1, deriv w u * P A u) atTop
      (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := (-1 : ℝ)) (b := 1) (μ := volume) (l := atTop)
      (F := fun A u ↦ deriv w u * P A u) (f := fun _ ↦ (0 : ℝ)) (fun u ↦ ‖deriv w u‖ * D)
      (Eventually.of_forall fun A ↦
        ((hw.continuous_deriv_one.continuousOn.mul (hPc A)).intervalIntegrable).1.aestronglyMeasurable)
      (Eventually.of_forall fun A ↦ ae_of_all _ fun u hu ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound A u hu) (norm_nonneg _))
      ((hw.continuous_deriv_one.norm.mul continuous_const).intervalIntegrable _ _)
      (ae_of_all _ fun u _ ↦ by simpa using (hP u).const_mul (deriv w u))
    simpa using h
  have hcenter : Tendsto (fun A : ℝ ↦ ∫ u in (-1 : ℝ)..1, w u * G A u) atTop (𝓝 0) := by
    -- Both endpoint terms vanish, so no endpoint condition on the weight is needed.
    have h := (((hP 1).const_mul (w 1)).sub ((hP (-1)).const_mul (w (-1)))).sub hInt
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun A ↦ ?_
    rw [← hw.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul (hPac A)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hGi A (-1) 1).ae_hasDerivAt_integral] with u hu hu'
    rw [(hu (uIoc_subset_uIcc hu') 0 (by norm_num [uIcc_of_le])).deriv]
  have h := hcenter.add (tendsto_const_nhds (x := L * ∫ u in (-1 : ℝ)..1, w u))
  rw [zero_add] at h
  refine h.congr fun A ↦ ?_
  have hLw : IntervalIntegrable (fun u ↦ L * w u) volume (-1) 1 :=
    (continuous_const.mul hw.continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((hGi A (-1) 1).continuousOn_mul hw.continuous.continuousOn) hLw]
  exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [G, g]; ring

/-- The vertical section of a unit four-dimensional ball, with the unit three-ball
volume factored out. It is used on `[-1,1]`. -/
def fourBallVerticalProfile (u : ℝ) : ℝ := (1 - u ^ 2) ^ (3 / 2 : ℝ)

theorem contDiff_fourBallVerticalProfile : ContDiff ℝ 1 fourBallVerticalProfile := by
  exact (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num : ((1 : ℕ) : ℝ) ≤ 3 / 2)).comp
    (contDiff_const.sub (contDiff_id.pow 2))

theorem integral_fourBallVerticalProfile_pos :
    0 < ∫ u in (-1 : ℝ)..1, fourBallVerticalProfile u := by
  apply intervalIntegral.integral_pos (by norm_num)
    contDiff_fourBallVerticalProfile.continuous.continuousOn
  · intro u hu
    have hleft : 0 ≤ u + 1 := by linarith [hu.1]
    have hbase : 0 ≤ 1 - u ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hleft]
    exact Real.rpow_nonneg hbase _
  · exact ⟨0, by norm_num, by norm_num [fourBallVerticalProfile]⟩

end FiniteAffineJamming
