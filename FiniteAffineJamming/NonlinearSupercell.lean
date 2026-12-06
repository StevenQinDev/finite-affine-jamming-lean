import FiniteAffineJamming.LocalIsolation
import FiniteAffineJamming.SupercellJamming
import FiniteAffineJamming.VolumeDerivative
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Instances.Matrix

/-!
# Nonlinear isolation of rectangular supercells

The Gram matrix describes a general spatial period map with one vertex fixed. Contact inequalities
use exact squared distances, and the volume inequality uses the determinant.
-/

open scoped BigOperators Matrix Topology
open Filter
open ContinuousLinearMap

noncomputable section

namespace FiniteAffineJamming

variable {M L1 L2 L3 : ℕ} [NeZero M]

/-- Vertex used to fix the translation. -/
def referenceVertex (M L1 L2 L3 : ℕ) [NeZero M] : SuperCell M L1 L2 L3 :=
  (⟨0, NeZero.pos M⟩, (0, 0, 0))

/-- Vertex labels other than the pinned reference vertex. -/
abbrev UnpinnedVertex (M L1 L2 L3 : ℕ) [NeZero M] :=
  {p : SuperCell M L1 L2 L3 // p ≠ referenceVertex M L1 L2 L3}

noncomputable instance [NeZero L1] [NeZero L2] [NeZero L3] :
    Fintype (UnpinnedVertex M L1 L2 L3) := Fintype.ofFinite _

/-- Ten symmetric strain coordinates and four displacement coordinates at each unpinned vertex. -/
abbrev SupercellParameters (M L1 L2 L3 : ℕ) [NeZero M] :=
  (Fin 10 → ℝ) × (UnpinnedVertex M L1 L2 L3 → Fin 4 → ℝ)

private def strainCoord : Fin 4 → Fin 4 → Fin 10 :=
  ![![0, 4, 5, 6], ![4, 1, 7, 8], ![5, 7, 2, 9], ![6, 8, 9, 3]]

private def strainEntry (i j : Fin 4) : SupercellParameters M L1 L2 L3 →L[ℝ] ℝ :=
  (proj (strainCoord i j)).comp (fst ℝ _ _)

private def shiftEntry (p : SuperCell M L1 L2 L3) (i : Fin 4) :
    SupercellParameters M L1 L2 L3 →L[ℝ] ℝ := by
  let a : (Fin 4 → ℝ) →L[ℝ] ℝ := proj i
  exact if hp : p ≠ referenceVertex M L1 L2 L3 then
    let b : (UnpinnedVertex M L1 L2 L3 → Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      proj ⟨p, hp⟩
    a.comp (b.comp (snd ℝ _ _))
  else 0

/-- Tuple coordinates as a function on the four matrix indices. -/
def vec4Coordinates (v : Vec4) : Fin 4 → ℝ := ![v.1, v.2.1, v.2.2.1, v.2.2.2]

private def strain (s : Fin 10 → ℝ) : Sym4 :=
  ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9⟩

private def shift (x : SupercellParameters M L1 L2 L3) (p : SuperCell M L1 L2 L3) : Vec4 :=
  (shiftEntry p 0 x, shiftEntry p 1 x, shiftEntry p 2 x, shiftEntry p 3 x)

variable [NeZero L1] [NeZero L2] [NeZero L3]

private def quadraticMargin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4 → ℝ) (f : Fin 4 → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∑ i, ((a i + f i x) ^ 2 - a i ^ 2)

private def quadraticLinearization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4 → ℝ) (f : Fin 4 → E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  ∑ i, (2 * a i) • f i

/-- The displacement of a quotient vertex in the pinned translation gauge. -/
def supercellDisplacement (x : SupercellParameters M L1 L2 L3) (p : SuperCell M L1 L2 L3) :
    Fin 4 → ℝ :=
  fun i => shiftEntry p i x

omit [NeZero L1] [NeZero L2] [NeZero L3] in
@[simp] theorem supercellDisplacement_reference (x : SupercellParameters M L1 L2 L3) :
    supercellDisplacement x (referenceVertex M L1 L2 L3) = 0 := by
  funext i
  simp [supercellDisplacement, shiftEntry]

theorem scalar_margin_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : E →L[ℝ] ℝ) :
    HasFDerivAt (fun x => (a + f x) ^ 2 - a ^ 2) ((2 * a) • f) 0 := by
  have h := (f.hasFDerivAt (x := 0)).const_add a
  simpa [two_nsmul, two_mul] using (h.pow 2).sub_const (a ^ 2)

private theorem sum_margin_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4 → ℝ) (f : Fin 4 → E →L[ℝ] ℝ) :
    HasFDerivAt (quadraticMargin a f) (quadraticLinearization a f) 0 :=
  HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => scalar_margin_derivative (a i) (f i)

omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem trace_apply (x : SupercellParameters M L1 L2 L3) :
    (∑ i : Fin 4, strainEntry i i) x = (strain x.1).trace := by
  simp [Fin.sum_univ_four, strainEntry, strainCoord, strain, Sym4.trace]

omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem eq_zero_of_strain_shift {x : SupercellParameters M L1 L2 L3}
    (hE : strain x.1 = Sym4.zero) (hu : ∀ p, shift x p = shift x (referenceVertex M L1 L2 L3)) :
    x = 0 := by
  have hbase : shift x (referenceVertex M L1 L2 L3) = 0 := by simp [shift, shiftEntry]
  have hshift (p) : shift x p = 0 := (hu p).trans hbase
  apply Prod.ext
  · funext i
    fin_cases i
    · exact congrArg Sym4.e11 hE
    · exact congrArg Sym4.e22 hE
    · exact congrArg Sym4.e33 hE
    · exact congrArg Sym4.e44 hE
    · exact congrArg Sym4.e12 hE
    · exact congrArg Sym4.e13 hE
    · exact congrArg Sym4.e14 hE
    · exact congrArg Sym4.e23 hE
    · exact congrArg Sym4.e24 hE
    · exact congrArg Sym4.e34 hE
  · funext p i
    have hp := p.property
    have h := hshift p.val
    fin_cases i
    · simpa [shift, shiftEntry, hp] using congrArg Prod.fst h
    · simpa [shift, shiftEntry, hp] using congrArg (fun w => w.2.1) h
    · simpa [shift, shiftEntry, hp] using congrArg (fun w => w.2.2.1) h
    · simpa [shift, shiftEntry, hp] using congrArg (fun w => w.2.2.2) h

private abbrev Edge (M L1 L2 L3 : ℕ) :=
  Vec4 × SuperCell M L1 L2 L3 × SuperCell M L1 L2 L3

/-- Forward contact edges, distinguished by their reference vectors as well as endpoint labels. -/
def supercellForwardEdges (ξ : Fin M → LayerType) : Set (Edge M L1 L2 L3) :=
  {e | (∃ (p : SuperCell M L1 L2 L3) (k : Fin 6),
      e = (intraContacts k, p, (p.1, stepIntra p.2 k))) ∨
    (∃ (p : SuperCell M L1 L2 L3) (k : Fin 4), ξ p.1 = .T ∧
      e = (interContactsT k, p, (nextLayer p.1, stepInterT p.2 k))) ∨
    (∃ (p : SuperCell M L1 L2 L3) (k : Fin 6), ξ p.1 = .O ∧
      e = (interContactsO k, p, (nextLayer p.1, stepInterO p.2 k)))}

private theorem zero_of_contact_extensions (ξ : Fin M → LayerType)
    (x : SupercellParameters M L1 L2 L3) (hvol : (strain x.1).trace ≤ 0)
    (hc : ∀ e : Edge M L1 L2 L3, e ∈ supercellForwardEdges ξ →
      0 ≤ contactExt (strain x.1) e.1 (shift x e.2.1) (shift x e.2.2)) :
    x = 0 := by
  have hflex : FeasibleSupercellFlex M L1 L2 L3 ξ (strain x.1) (shift x) := by
    refine ⟨hvol, ?_, ?_⟩
    · intro n p k
      exact hc (intraContacts k, (n, p), (n, stepIntra p k)) (Or.inl ⟨(n, p), k, rfl⟩)
    · intro n p
      cases hn : ξ n with
      | T =>
        intro k
        exact hc (interContactsT k, (n, p), (nextLayer n, stepInterT p k)) (Or.inr (Or.inl ⟨(n, p), k, hn, rfl⟩))
      | O =>
        intro k
        exact hc (interContactsO k, (n, p), (nextLayer n, stepInterO p k)) (Or.inr (Or.inr ⟨(n, p), k, hn, rfl⟩))
  obtain ⟨hE, hu⟩ := consistent_supercell_strict_jamming M L1 L2 L3 ξ _ _ hflex
  exact eq_zero_of_strain_shift hE hu

/-- The symmetric metric of the cell in material coordinates. The strain is half the change
of the metric from the identity, so its first variation agrees with the symmetric strain. -/
def supercellMetric (x : SupercellParameters M L1 L2 L3) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + Matrix.of (fun i j => ((2 : ℝ) • strainEntry i j) x)

private def shiftDifference (p q : SuperCell M L1 L2 L3) (i : Fin 4) :
    SupercellParameters M L1 L2 L3 →L[ℝ] ℝ :=
  shiftEntry q i - shiftEntry p i

private def materialEdge (v : Vec4) (p q : SuperCell M L1 L2 L3)
    (x : SupercellParameters M L1 L2 L3) : Fin 4 → ℝ :=
  fun i => vec4Coordinates v i + shiftDifference p q i x

private def metricChange (v : Vec4) (p q : SuperCell M L1 L2 L3)
    (x : SupercellParameters M L1 L2 L3) : ℝ :=
  ∑ i, ∑ j, strainEntry i j x * (materialEdge v p q x i * materialEdge v p q x j)

private def metricChangeLinearization (v : Vec4) :
    SupercellParameters M L1 L2 L3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, (vec4Coordinates v i * vec4Coordinates v j) • strainEntry i j

private theorem metricChange_derivative (v : Vec4) (p q : SuperCell M L1 L2 L3) :
    HasFDerivAt (metricChange v p q) (metricChangeLinearization v) 0 := by
  unfold metricChange metricChangeLinearization
  refine HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => ?_
  have he (k : Fin 4) :
      HasFDerivAt (fun x => materialEdge v p q x k) (shiftDifference p q k) 0 := by
    exact ((shiftDifference p q k).hasFDerivAt).const_add (vec4Coordinates v k)
  have h := (strainEntry i j).hasFDerivAt (x := 0) |>.fun_mul ((he i).fun_mul (he j))
  simpa [materialEdge] using h

/-- Squared contact margin when displacements are specified in the reference material
coordinates and the spatial period map is represented by its Gram matrix. -/
def supercellMetricMargin (v : Vec4) (p q : SuperCell M L1 L2 L3)
    (x : SupercellParameters M L1 L2 L3) : ℝ :=
  quadraticMargin (vec4Coordinates v) (shiftDifference p q) x + 2 * metricChange v p q x

private def metricMarginLinearization (v : Vec4) (p q : SuperCell M L1 L2 L3) :
    SupercellParameters M L1 L2 L3 →L[ℝ] ℝ :=
  quadraticLinearization (vec4Coordinates v) (shiftDifference p q) + (2 : ℝ) • metricChangeLinearization v

private theorem metricMargin_derivative (v : Vec4) (p q : SuperCell M L1 L2 L3) :
    HasFDerivAt (supercellMetricMargin v p q) (metricMarginLinearization v p q) 0 := by
  exact (sum_margin_derivative (vec4Coordinates v) (shiftDifference p q)).add
    ((metricChange_derivative v p q).const_mul 2)

private theorem metricMarginLinearization_apply (v : Vec4) (p q : SuperCell M L1 L2 L3)
    (x : SupercellParameters M L1 L2 L3) :
    metricMarginLinearization v p q x = 2 * contactExt (strain x.1) v (shift x p) (shift x q) := by
  rcases v with ⟨a, b, c, d⟩
  simp [metricMarginLinearization, quadraticLinearization, metricChangeLinearization,
    shiftDifference, Fin.sum_univ_four, strainEntry, strainCoord, vec4Coordinates,
    contactExt, strain, shift, Sym4.quad, dot4, sub4]
  ring

/-- Local isolation in material coordinates with an arbitrary nearby period metric.
No assumption of a symmetric spatial period map is made. -/
theorem metric_supercell_local_isolation (ξ : Fin M → LayerType) :
    ∃ ε > (0 : ℝ), ∀ x : SupercellParameters M L1 L2 L3, ‖x‖ < ε →
      (supercellMetric x).det ≤ 1 →
      (∀ e ∈ supercellForwardEdges ξ, 0 ≤ supercellMetricMargin e.1 e.2.1 e.2.2 x) →
      x = 0 := by
  let I := Option (supercellForwardEdges (L1 := L1) (L2 := L2) (L3 := L3) ξ)
  let A (i j : Fin 4) : SupercellParameters M L1 L2 L3 →L[ℝ] ℝ := (2 : ℝ) • strainEntry i j
  let g (i : I) (x : SupercellParameters M L1 L2 L3) :=
    match i with
    | none => 1 - (supercellMetric x).det
    | some e => supercellMetricMargin e.val.1 e.val.2.1 e.val.2.2 x
  let L (i : I) : SupercellParameters M L1 L2 L3 →L[ℝ] ℝ :=
    match i with
    | none => -(∑ i : Fin 4, A i i)
    | some e => metricMarginLinearization e.val.1 e.val.2.1 e.val.2.2
  have hg (i : I) : g i 0 = 0 := by
    cases i
    · change 1 - (supercellMetric (0 : SupercellParameters M L1 L2 L3)).det = 0
      have h : supercellMetric (0 : SupercellParameters M L1 L2 L3) = 1 := by
        ext i j
        simp [supercellMetric]
      rw [h, Matrix.det_one, sub_self]
    · simp [g, supercellMetricMargin, quadraticMargin, metricChange]
  have hd (i : I) : HasFDerivAt (g i) (L i) 0 := by
    cases i
    · exact (hasFDerivAt_det_one_add A).const_sub 1
    · exact metricMargin_derivative ..
  obtain ⟨ε, hε, hisol⟩ := local_isolation_of_first_order_rigidity g L hg hd (by
    intro x hx
    have hvol := hx none
    change 0 ≤ (-(∑ i : Fin 4, A i i)) x at hvol
    have htrace : (∑ i : Fin 4, A i i) x = 2 * (strain x.1).trace := by
      have ht := trace_apply x
      simp [Fin.sum_univ_four, A] at ht ⊢
      linarith
    rw [neg_apply, htrace] at hvol
    refine zero_of_contact_extensions ξ x (by linarith) fun e he => ?_
    have h := hx (some ⟨e, he⟩)
    change 0 ≤ metricMarginLinearization e.1 e.2.1 e.2.2 x at h
    rw [metricMarginLinearization_apply] at h
    linarith)
  refine ⟨ε, hε, fun x hx hvol hcontact => hisol x hx ?_⟩
  intro i
  cases i with
  | none => exact sub_nonneg.mpr hvol
  | some e => exact hcontact e.val e.property


/-- Spatial data consist of a general period map and all quotient displacements. -/
abbrev SpatialSupercell (M L1 L2 L3 : ℕ) :=
  Matrix (Fin 4) (Fin 4) ℝ × (SuperCell M L1 L2 L3 → Fin 4 → ℝ)

private def independentEntry (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 10 → ℝ :=
  ![A 0 0, A 1 1, A 2 2, A 3 3, A 0 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 3]

private def toMaterialParameters (y : SpatialSupercell M L1 L2 L3) :
    SupercellParameters M L1 L2 L3 :=
  (fun k => independentEntry (y.1ᵀ * y.1 - 1) k / 2,
    fun p => y.1⁻¹ *ᵥ (y.2 p.val - y.2 (referenceVertex M L1 L2 L3)))

omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem material_metric (y : SpatialSupercell M L1 L2 L3) :
    supercellMetric (toMaterialParameters y) = y.1ᵀ * y.1 := by
  have hs : (y.1ᵀ * y.1)ᵀ = y.1ᵀ * y.1 := by simp [Matrix.transpose_mul]
  have he (i j : Fin 4) : (y.1ᵀ * y.1) j i = (y.1ᵀ * y.1) i j :=
    congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hs
  have hE : Matrix.of (fun i j => ((2 : ℝ) • strainEntry i j) (toMaterialParameters y)) =
      y.1ᵀ * y.1 - 1 := by
    ext i j
    simp only [Matrix.of_apply, smul_apply, smul_eq_mul, strainEntry, comp_apply, proj_apply,
      toMaterialParameters]
    fin_cases i <;> fin_cases j <;>
      simp [independentEntry, strainCoord, Matrix.sub_apply,
        he 0 1, he 0 2, he 0 3, he 1 2, he 1 3, he 2 3] <;> ring
  rw [supercellMetric, hE]
  abel

omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem material_shift (y : SpatialSupercell M L1 L2 L3) (p : SuperCell M L1 L2 L3) :
    supercellDisplacement (toMaterialParameters y) p =
      y.1⁻¹ *ᵥ (y.2 p - y.2 (referenceVertex M L1 L2 L3)) := by
  by_cases hp : p = referenceVertex M L1 L2 L3
  · subst p
    simp
  · funext i
    simp [supercellDisplacement, shiftEntry, hp, toMaterialParameters]

private theorem material_metric_margin (y : SpatialSupercell M L1 L2 L3)
    (hy : IsUnit y.1.det) (v : Vec4) (p q : SuperCell M L1 L2 L3) :
    supercellMetricMargin v p q (toMaterialParameters y) =
      ∑ i, ((((y.1 *ᵥ vec4Coordinates v) i) + y.2 q i - y.2 p i) ^ 2 -
        vec4Coordinates v i ^ 2) := by
  let x := toMaterialParameters y
  let a := materialEdge v p q x
  have hm : supercellMetricMargin v p q x =
      a ⬝ᵥ (supercellMetric x *ᵥ a) - vec4Coordinates v ⬝ᵥ vec4Coordinates v := by
    simp only [supercellMetricMargin, quadraticMargin, metricChange, supercellMetric,
      Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Finset.sum_sub_distrib]
    have h1 : (∑ i, (vec4Coordinates v i + (shiftDifference p q i) x) ^ 2) = a ⬝ᵥ a := by
      simp [a, dotProduct, materialEdge, pow_two]
    have h2 : (∑ i, vec4Coordinates v i ^ 2) = vec4Coordinates v ⬝ᵥ vec4Coordinates v := by
      simp [dotProduct, pow_two]
    have h3 : 2 * (∑ i, ∑ j, (strainEntry i j) x *
          (materialEdge v p q x i * materialEdge v p q x j)) =
        a ⬝ᵥ (Matrix.of (fun i j => ((2 : ℝ) • strainEntry i j) x) *ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change 2 * ((strainEntry i j) x * (a i * a j)) = a i * (2 * (strainEntry i j) x * a j)
      ring
    rw [h1, h2, h3]
    ring
  have ha : y.1 *ᵥ a = y.1 *ᵥ vec4Coordinates v + (y.2 q - y.2 p) := by
    have he : a = vec4Coordinates v +
        (supercellDisplacement x q - supercellDisplacement x p) := by
      rfl
    rw [he, Matrix.mulVec_add, Matrix.mulVec_sub]
    change _ + (_ *ᵥ supercellDisplacement (toMaterialParameters y) q -
      _ *ᵥ supercellDisplacement (toMaterialParameters y) p) = _
    rw [material_shift, material_shift, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hy, Matrix.one_mulVec, Matrix.one_mulVec]
    abel
  change supercellMetricMargin v p q x = _
  rw [hm, show supercellMetric x = y.1ᵀ * y.1 from material_metric y,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, ha]
  simp only [dotProduct, Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply, pow_two]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem toMaterialParameters_zero :
    toMaterialParameters ((1, 0) : SpatialSupercell M L1 L2 L3) = 0 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [toMaterialParameters, independentEntry]
  · funext p
    simp [toMaterialParameters]

omit [NeZero L1] [NeZero L2] [NeZero L3] in
private theorem continuousAt_toMaterial :
    ContinuousAt (toMaterialParameters (M := M) (L1 := L1) (L2 := L2) (L3 := L3))
      ((1, 0) : SpatialSupercell M L1 L2 L3) := by
  have hA : Continuous (fun y : SpatialSupercell M L1 L2 L3 => y.1) := continuous_fst
  have hG : Continuous (fun y : SpatialSupercell M L1 L2 L3 => y.1ᵀ * y.1 - 1) :=
    (hA.matrix_transpose.matrix_mul hA).sub continuous_const
  have hstrain (i : Fin 10) : Continuous (fun y : SpatialSupercell M L1 L2 L3 =>
      independentEntry (y.1ᵀ * y.1 - 1) i / 2) := by
    fin_cases i <;> exact (hG.matrix_elem _ _).div_const 2
  have hinv : ContinuousAt (fun A : Matrix (Fin 4) (Fin 4) ℝ => A⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  have hAat : ContinuousAt (fun y : SpatialSupercell M L1 L2 L3 => y.1) (1, 0) :=
    hA.continuousAt
  have hpull : ContinuousAt (fun y : SpatialSupercell M L1 L2 L3 => y.1⁻¹) (1, 0) :=
    hinv.comp_of_eq hAat rfl
  have hu (p : UnpinnedVertex M L1 L2 L3) :
      Continuous (fun y : SpatialSupercell M L1 L2 L3 =>
        y.2 p.val - y.2 (referenceVertex M L1 L2 L3)) :=
    ((continuous_apply p.val).comp continuous_snd).sub
      ((continuous_apply (referenceVertex M L1 L2 L3)).comp continuous_snd)
  have hshift (p : UnpinnedVertex M L1 L2 L3) :
      ContinuousAt (fun y : SpatialSupercell M L1 L2 L3 =>
        y.1⁻¹ *ᵥ (y.2 p.val - y.2 (referenceVertex M L1 L2 L3))) (1, 0) := by
    apply continuousAt_pi.mpr
    intro i
    have hh (j : Fin 4) : ContinuousAt (fun y : SpatialSupercell M L1 L2 L3 =>
        y.1⁻¹ i j * (y.2 p.val - y.2 (referenceVertex M L1 L2 L3)) j) (1, 0) :=
      ((continuous_apply j).continuousAt.comp' ((continuous_apply i).continuousAt.comp' hpull)).mul
        ((continuous_apply j).continuousAt.comp' (hu p).continuousAt)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact ((hh 0).add (hh 1)).add (hh 2) |>.add (hh 3)
  exact (continuous_pi hstrain).continuousAt.prodMk (continuousAt_pi.mpr hshift)

/-- Every sufficiently small feasible spatial deformation of a rectangular supercell is a
rotation and translation. This statement allows nonsymmetric period maps and arbitrary
translations of the reference vertex. -/
theorem spatial_supercell_local_isolation (ξ : Fin M → LayerType) :
    ∀ᶠ y : SpatialSupercell M L1 L2 L3 in 𝓝 (1, 0),
      y.1.det ≤ 1 →
      (∀ e ∈ supercellForwardEdges ξ, 0 ≤
        ∑ i, ((((y.1 *ᵥ vec4Coordinates e.1) i) + y.2 e.2.2 i - y.2 e.2.1 i) ^ 2 -
          vec4Coordinates e.1 i ^ 2)) →
      y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 ∧ ∀ p, y.2 p = y.2 (referenceVertex M L1 L2 L3) := by
  obtain ⟨ε, hε, hisol⟩ := metric_supercell_local_isolation (L1 := L1) (L2 := L2) (L3 := L3) ξ
  have hc := continuousAt_toMaterial (M := M) (L1 := L1) (L2 := L2) (L3 := L3)
  have hsmall := hc.norm.eventually_lt (continuousAt_const (y := ε)) (by simpa [toMaterialParameters_zero])
  have hdet : Continuous (fun y : SpatialSupercell M L1 L2 L3 => y.1.det) :=
    continuous_fst.matrix_det
  have hpos := (continuousAt_const (y := (0 : ℝ))).eventually_lt hdet.continuousAt
    (by simp : (0 : ℝ) < (((1, 0) : SpatialSupercell M L1 L2 L3).1).det)
  filter_upwards [hsmall, hpos] with y hy hp hvol hedges
  have hu : IsUnit y.1.det := isUnit_iff_ne_zero.mpr (ne_of_gt hp)
  have hgramvol : (supercellMetric (toMaterialParameters y)).det ≤ 1 := by
    rw [material_metric, Matrix.det_mul, Matrix.det_transpose]
    have hp' : 0 ≤ y.1.det := hp.le
    nlinarith [mul_nonneg hp' (sub_nonneg.mpr hvol)]
  have hz := hisol _ hy hgramvol fun e he => by
    rw [material_metric_margin y hu]
    exact hedges e he
  have hG : y.1ᵀ * y.1 = 1 := by
    rw [← material_metric y, hz]
    ext i j
    simp [supercellMetric]
  have hdet_sq : y.1.det * y.1.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hG
  have hdet_one : y.1.det = 1 := by
    rcases mul_eq_zero.mp (show (y.1.det - 1) * (y.1.det + 1) = 0 by nlinarith) with h | h <;>
      linarith
  refine ⟨hG, hdet_one, fun p => ?_⟩
  have hs := material_shift y p
  rw [hz] at hs
  have hzero : supercellDisplacement (0 : SupercellParameters M L1 L2 L3) p = 0 := by
    funext i
    simp [supercellDisplacement]
  rw [hzero] at hs
  have hm := congrArg (fun v => y.1 *ᵥ v) hs
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at hm
  exact sub_eq_zero.mp hm.symm

end FiniteAffineJamming
