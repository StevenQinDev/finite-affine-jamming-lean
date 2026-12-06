import FiniteAffineJamming.FCCBasis
import FiniteAffineJamming.NonlinearSupercell

/-!
# Finite rearrangements in an arbitrary infinite stack

Three families of horizontal contact chains and one family of upward chains
suffice to exclude finitely supported strut flexes. The same constraints
then exclude sufficiently small finite rearrangements at fixed affine map.
-/

open scoped BigOperators Matrix
open ContinuousLinearMap

noncomputable section

namespace FiniteAffineJamming

abbrev StackLabel := ℤ × HIdx

/-- Forward steps along the three horizontal basis axes and the layer index. -/
def chainStep (p : StackLabel) : Fin 4 → StackLabel :=
  ![(p.1, stepIntraZ p.2 0), (p.1, stepIntraZ p.2 2), (p.1, stepIntraZ p.2 4),
    (p.1 + 1, p.2)]

def chainVector (ξ : ℤ → LayerType) (p : StackLabel) : Fin 4 → Vec4 :=
  ![intraContacts 0, intraContacts 2, intraContacts 4,
    match ξ p.1 with | .T => interContactsT 0 | .O => interContactsO 0]

private theorem chainVector_eq (ξ : ℤ → LayerType) (p : StackLabel) (k : Fin 4) :
    let q := chainStep p k
    sub4 (centerByBasis ξ q.1 q.2) (centerByBasis ξ p.1 p.2) = chainVector ξ p k := by
  fin_cases k
  · exact centerByBasis_stepIntra ξ p.1 p.2 0
  · exact centerByBasis_stepIntra ξ p.1 p.2 2
  · exact centerByBasis_stepIntra ξ p.1 p.2 4
  · cases h : ξ p.1 with
    | T => simpa [chainStep, chainVector, h, stepInterTZ] using
        centerByBasis_stepInterT ξ h p.2 0
    | O => simpa [chainStep, chainVector, h, stepInterOZ] using
        centerByBasis_stepInterO ξ h p.2 0

private theorem chainVector_unit (ξ : ℤ → LayerType) (p : StackLabel) (k : Fin 4) :
    distSq4 (chainVector ξ p k) (0, 0, 0, 0) = 1 := by
  fin_cases k
  · exact intraContacts_unit 0
  · exact intraContacts_unit 2
  · exact intraContacts_unit 4
  · cases h : ξ p.1 with
    | T => simpa [chainVector, h] using interContactsT_unit 0
    | O => simpa [chainVector, h] using interContactsO_unit 0

private theorem chainStep_ne (p : StackLabel) (k : Fin 4) : p ≠ chainStep p k := by
  intro h
  fin_cases k
  · have e := congrArg (fun q : StackLabel => q.2.1) h
    change p.2.1 = p.2.1 + 1 at e
    omega
  · have e := congrArg (fun q : StackLabel => q.2.2.1) h
    change p.2.2.1 = p.2.2.1 + 1 at e
    omega
  · have e := congrArg (fun q : StackLabel => q.2.2.2) h
    change p.2.2.2 = p.2.2.2 + 1 at e
    omega
  · have e := congrArg Prod.fst h
    change p.1 = p.1 + 1 at e
    omega

private theorem line_velocity_zero (S : Finset StackLabel) (line : ℤ → StackLabel)
    (coord : StackLabel → ℤ) (hcoord : ∀ t, coord (line t) = t)
    (g : ℤ → ℝ) (hmono : ∀ t, g t ≤ g (t + 1))
    (hzero : ∀ t, line t ∉ S → g t = 0) : ∀ t, g t = 0 := by
  have hf := S.finite_toSet.image coord
  obtain ⟨a, ha⟩ := hf.bddBelow
  obtain ⟨b, hb⟩ := hf.bddAbove
  have hg := monotone_int_of_le_succ hmono
  intro t
  let l := min t (a - 1)
  let r := max t (b + 1)
  have hl : line l ∉ S := by
    intro h
    have he : l ∈ coord '' (↑S : Set StackLabel) := ⟨line l, h, hcoord l⟩
    have := ha he
    have : l ≤ a - 1 := min_le_right _ _
    omega
  have hr : line r ∉ S := by
    intro h
    have he : r ∈ coord '' (↑S : Set StackLabel) := ⟨line r, h, hcoord r⟩
    have := hb he
    have : b + 1 ≤ r := le_max_right _ _
    omega
  have hlt := hg (min_le_left t (a - 1))
  have hrt := hg (le_max_left t (b + 1))
  rw [hzero l hl] at hlt
  rw [hzero r hr] at hrt
  exact le_antisymm hrt hlt

/-- The first three chain families already fix the horizontal velocity. -/
theorem finiteSupport_horizontal_chain_rigidity (ξ : ℤ → LayerType)
    (S : Finset StackLabel) (u : StackLabel → Fin 4 → ℝ) (hS : ∀ p ∉ S, u p = 0)
    (hflex : ∀ p (k : Fin 4), k.val < 3 →
      0 ≤ vec4Coordinates (chainVector ξ p k) ⬝ᵥ (u (chainStep p k) - u p)) :
    ∀ p, u p 0 = 0 ∧ u p 1 = 0 ∧ u p 2 = 0 := by
  have h0 (p : StackLabel) : u p 0 + u p 1 = 0 := by
    let line (t : ℤ) : StackLabel := (p.1, t, p.2.2.1, p.2.2.2)
    refine line_velocity_zero S line (fun q => q.2.1) (fun _ => rfl)
      (fun t => u (line t) 0 + u (line t) 1) ?_ (fun t ht => by simp [hS _ ht]) p.2.1
    intro t
    have h := hflex (line t) 0 (by decide)
    simp [chainVector, chainStep, intraContacts, stepIntraZ, line, dotProduct,
      Fin.sum_univ_four, vec4Coordinates, ← mul_add] at h
    dsimp [line]
    linarith only [h]
  have h1 (p : StackLabel) : u p 0 + u p 2 = 0 := by
    let line (t : ℤ) : StackLabel := (p.1, p.2.1, t, p.2.2.2)
    refine line_velocity_zero S line (fun q => q.2.2.1) (fun _ => rfl)
      (fun t => u (line t) 0 + u (line t) 2) ?_ (fun t ht => by simp [hS _ ht]) p.2.2.1
    intro t
    have h := hflex (line t) 1 (by decide)
    simp [chainVector, chainStep, intraContacts, stepIntraZ, line, dotProduct,
      Fin.sum_univ_four, vec4Coordinates, ← mul_add] at h
    dsimp [line]
    linarith only [h]
  have h2 (p : StackLabel) : u p 1 + u p 2 = 0 := by
    let line (t : ℤ) : StackLabel := (p.1, p.2.1, p.2.2.1, t)
    refine line_velocity_zero S line (fun q => q.2.2.2) (fun _ => rfl)
      (fun t => u (line t) 1 + u (line t) 2) ?_ (fun t ht => by simp [hS _ ht]) p.2.2.2
    intro t
    have h := hflex (line t) 2 (by decide)
    simp [chainVector, chainStep, intraContacts, stepIntraZ, line, dotProduct,
      Fin.sum_univ_four, vec4Coordinates, ← mul_add] at h
    dsimp [line]
    linarith only [h]
  have z0 (p : StackLabel) : u p 0 = 0 := by linarith [h0 p, h1 p, h2 p]
  have z1 (p : StackLabel) : u p 1 = 0 := by linarith [h0 p, z0 p]
  have z2 (p : StackLabel) : u p 2 = 0 := by linarith [h1 p, z0 p]
  exact fun p => ⟨z0 p, z1 p, z2 p⟩

/-- A finite-support first-order strut motion with fixed affine map vanishes. Only the
selected four contact families are required. The stack word need not be periodic. -/
theorem finiteSupport_strut_rigidity (ξ : ℤ → LayerType) (S : Finset StackLabel)
    (u : StackLabel → Fin 4 → ℝ) (hS : ∀ p ∉ S, u p = 0)
    (hflex : ∀ p k, 0 ≤ vec4Coordinates (chainVector ξ p k) ⬝ᵥ
      (u (chainStep p k) - u p)) :
    ∀ p, u p = 0 := by
  have h := finiteSupport_horizontal_chain_rigidity ξ S u hS (fun p k _ => hflex p k)
  have z0 (p : StackLabel) := (h p).1
  have z1 (p : StackLabel) := (h p).2.1
  have z2 (p : StackLabel) := (h p).2.2
  have z3 (p : StackLabel) : u p 3 = 0 := by
    let line (t : ℤ) : StackLabel := (t, p.2)
    refine line_velocity_zero S line Prod.fst (fun _ => rfl)
      (fun t => u (line t) 3) ?_ (fun t ht => by simp [hS _ ht]) p.1
    intro t
    have h := hflex (line t) 3
    have he : (chainVector ξ (line t) 3).2.2.2 = layerHeight (ξ t) := by
      cases hξ : ξ t <;> simp [chainVector, line, hξ, interContactsT, interContactsO]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, z0, z1, z2, sub_self,
      mul_zero, zero_add] at h
    change 0 ≤ (chainVector ξ (line t) 3).2.2.2 *
      (u (line (t + 1)) 3 - u (line t) 3) at h
    rw [he] at h
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (layerHeight_pos _)).mp h)
  intro p
  funext i
  fin_cases i
  · exact z0 p
  · exact z1 p
  · exact z2 p
  · exact z3 p


/-- Extend an assignment on the finite moved set by zero. -/
def extendFiniteShift (S : Finset StackLabel) (u : S → Fin 4 → ℝ)
    (p : StackLabel) : Fin 4 → ℝ :=
  if hp : p ∈ S then u ⟨p, hp⟩ else 0

private def evalFiniteShift (S : Finset StackLabel) (p : StackLabel) (i : Fin 4) :
    (S → Fin 4 → ℝ) →L[ℝ] ℝ :=
  let a : (Fin 4 → ℝ) →L[ℝ] ℝ := proj i
  if hp : p ∈ S then
    let b : (S → Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := proj (⟨p, hp⟩ : S)
    a.comp b
  else 0

private theorem evalFiniteShift_apply (S : Finset StackLabel) (p : StackLabel) (i : Fin 4)
    (u : S → Fin 4 → ℝ) :
    evalFiniteShift S p i u = extendFiniteShift S u p i := by
  by_cases hp : p ∈ S <;> simp [evalFiniteShift, extendFiniteShift, hp]

/-- Sufficiently small rearrangements of any finite set of spheres in an arbitrary infinite
stack are trivial whenever the original contacts stay at distance at least one. The
test needs only the forward chain contacts incident to the moved set. -/
theorem finiteSupport_local_jamming_on_chains (ξ : ℤ → LayerType) (S : Finset StackLabel) :
    ∃ ε > (0 : ℝ), ∀ u : S → Fin 4 → ℝ, ‖u‖ < ε →
      (∀ p : StackLabel, ∀ k : Fin 4, let q := chainStep p k
        p ∈ S ∨ q ∈ S →
        1 ≤ ∑ i, ((vec4Coordinates (centerByBasis ξ q.1 q.2) i + extendFiniteShift S u q i) -
          (vec4Coordinates (centerByBasis ξ p.1 p.2) i + extendFiniteShift S u p i)) ^ 2) →
      u = 0 := by
  let a (e : StackLabel × Fin 4) := vec4Coordinates (chainVector ξ e.1 e.2)
  let D (e : StackLabel × Fin 4) (i : Fin 4) :=
    evalFiniteShift S (chainStep e.1 e.2) i - evalFiniteShift S e.1 i
  let g (e : StackLabel × Fin 4) (u : S → Fin 4 → ℝ) :=
    ∑ i, ((a e i + D e i u) ^ 2 - a e i ^ 2)
  let L (e : StackLabel × Fin 4) : (S → Fin 4 → ℝ) →L[ℝ] ℝ :=
    ∑ i, (2 * a e i) • D e i
  have hzero (e) : g e 0 = 0 := by simp [g]
  have hd (e) : HasFDerivAt (g e) (L e) 0 :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => scalar_margin_derivative (a e i) (D e i)
  obtain ⟨ε, hε, hisol⟩ := local_isolation_of_first_order_rigidity g L hzero hd (by
    intro u hu
    have hz := finiteSupport_strut_rigidity ξ S (extendFiniteShift S u)
      (fun p hp => by simp [extendFiniteShift, hp]) (fun p k => by
        have h := hu (p, k)
        have he : L (p, k) u = 2 * (a (p, k) ⬝ᵥ
            (extendFiniteShift S u (chainStep p k) - extendFiniteShift S u p)) := by
          simp [L, D, evalFiniteShift_apply, dotProduct, Finset.mul_sum, mul_assoc]
        rw [he] at h
        linarith)
    funext p i
    simpa [extendFiniteShift, p.property] using congrFun (hz p.val) i)
  refine ⟨ε, hε, fun u hu hsep => hisol u hu ?_⟩
  intro ⟨p, k⟩
  let q := chainStep p k
  by_cases he : p ∈ S ∨ q ∈ S
  swap
  · obtain ⟨hp, hq⟩ := not_or.mp he
    unfold g
    simp [D, evalFiniteShift_apply, extendFiniteShift, hp, hq, q]
  have hn := hsep p k he
  have hv : a (p, k) =
      vec4Coordinates (centerByBasis ξ q.1 q.2) -
        vec4Coordinates (centerByBasis ξ p.1 p.2) := by
    dsimp only [a, Prod.fst, Prod.snd]
    rw [show chainVector ξ p k = sub4 (centerByBasis ξ q.1 q.2)
      (centerByBasis ξ p.1 p.2) from (chainVector_eq ξ p k).symm]
    funext i
    fin_cases i <;> rfl
  have hunit : ∑ i, a (p, k) i ^ 2 = 1 := by
    have h := chainVector_unit ξ p k
    obtain ⟨v0, v1, v2, v3⟩ := chainVector ξ p k
    simpa [a, vec4Coordinates, distSq4, Fin.sum_univ_four] using h
  have hg : g (p, k) u =
      (∑ i, ((vec4Coordinates (centerByBasis ξ q.1 q.2) i + extendFiniteShift S u q i) -
        (vec4Coordinates (centerByBasis ξ p.1 p.2) i + extendFiniteShift S u p i)) ^ 2) - 1 := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, hunit]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D, sub_apply, evalFiniteShift_apply, hv, Pi.sub_apply, q]
    ring
  rw [hg]
  linarith


open scoped Topology
open Filter

/-- Spatial affine map and displacements supported on a specified finite set. -/
abbrev CompactAffineParameters (S : Finset StackLabel) :=
  Matrix (Fin 4) (Fin 4) ℝ × (S → Fin 4 → ℝ)

/-- Center positions obtained from an affine map of the whole stack and an additional
displacement at each of the finitely many moved sites. -/
def compactAffineCenter (ξ : ℤ → LayerType) {S : Finset StackLabel}
    (y : CompactAffineParameters S) (p : StackLabel) : Fin 4 → ℝ :=
  y.1 *ᵥ vec4Coordinates (centerByBasis ξ p.1 p.2) + extendFiniteShift S y.2 p

/-- Pairwise nonoverlap for the compact-affine deformation. -/
def CompactAffineNonoverlap (ξ : ℤ → LayerType) {S : Finset StackLabel}
    (y : CompactAffineParameters S) : Prop :=
  ∀ p q : StackLabel, p ≠ q →
    1 ≤ ∑ i, (compactAffineCenter ξ y q i - compactAffineCenter ξ y p i) ^ 2

private theorem coords_sub (v w : Vec4) :
    vec4Coordinates (sub4 v w) = vec4Coordinates v - vec4Coordinates w := by
  funext i
  fin_cases i <;> rfl

private theorem coords_sq (v : Vec4) : ∑ i, vec4Coordinates v i ^ 2 = distSq4 v (0, 0, 0, 0) := by
  rcases v with ⟨x, y, z, w⟩
  simp [Fin.sum_univ_four, vec4Coordinates, distSq4]

/-- Pairwise nonoverlap tested only inside one finite window. -/
def CompactAffineWindowNonoverlap (ξ : ℤ → LayerType) (W : Finset StackLabel)
    {S : Finset StackLabel} (y : CompactAffineParameters S) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
    1 ≤ ∑ i, (compactAffineCenter ξ y q i - compactAffineCenter ξ y p i) ^ 2

private def affineContactPatch (m : HIdx) : Finset StackLabel :=
  insert (0, m) (((Finset.univ : Finset (Fin 6)).image fun k => (0, stepIntraZ m k)) ∪
    ((Finset.univ : Finset (Fin 4)).image fun k => (1, stepInterTZ m k)) ∪
    ((Finset.univ : Finset (Fin 6)).image fun k => (1, stepInterOZ m k)))

/-- One finite contact patch outside the free sites already detects affine strain. -/
private theorem compactAffine_rotation_on_patch (ξ : ℤ → LayerType) (S : Finset StackLabel)
    (B : ℤ) (hB : ∀ p ∈ S, p.2.1 ≤ B) :
    ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0),
      y.1.det ≤ 1 → CompactAffineWindowNonoverlap ξ (affineContactPatch (B + 2, 0, 0)) y →
        y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 := by
  let m : HIdx := (B + 2, 0, 0)
  have hfar (p : StackLabel) (hp : B < p.2.1) : p ∉ S :=
    fun hs => (not_lt_of_ge (hB p hs)) hp
  have hi (k : Fin 6) : (0, stepIntraZ m k) ∈ affineContactPatch m := by
    simp only [affineContactPatch, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hTpatch (k : Fin 4) : (1, stepInterTZ m k) ∈ affineContactPatch m := by
    simp only [affineContactPatch, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hOpatch (k : Fin 6) : (1, stepInterOZ m k) ∈ affineContactPatch m := by
    simp only [affineContactPatch, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  let ξ₀ : Fin 1 → LayerType := fun _ => ξ 0
  let f (y : CompactAffineParameters S) : SpatialSupercell 1 1 1 1 := (y.1, 0)
  have hf : Continuous f := continuous_fst.prodMk continuous_const
  have ht : Tendsto f (𝓝 (1, 0)) (𝓝 (1, 0)) := hf.continuousAt
  filter_upwards [ht.eventually (spatial_supercell_local_isolation (L1 := 1) (L2 := 1) (L3 := 1) ξ₀)]
    with y hy hvol hsep
  have hm : (0, m) ∉ S := hfar (0, m) (by dsimp [m]; omega)
  have hocc (q : StackLabel) (hq : q ∉ S) (hqW : q ∈ affineContactPatch m) (v : Vec4)
      (hv : sub4 (centerByBasis ξ q.1 q.2) (centerByBasis ξ 0 m) = v)
      (hunit : distSq4 v (0, 0, 0, 0) = 1) :
      0 ≤ ∑ i, (((y.1 *ᵥ vec4Coordinates v) i) ^ 2 - vec4Coordinates v i ^ 2) := by
    have hne : (0, m) ≠ q := by
      rintro rfl
      rw [← hv] at hunit
      simp [sub4, distSq4] at hunit
    have h := hsep (0, m) (by simp [affineContactPatch, m]) q hqW hne
    have hv' := congrArg (fun w => y.1 *ᵥ vec4Coordinates w) hv
    rw [coords_sub, Matrix.mulVec_sub] at hv'
    change 1 ≤ ∑ i, (compactAffineCenter ξ y q i - compactAffineCenter ξ y (0, m) i) ^ 2 at h
    rw [Finset.sum_sub_distrib, coords_sq, hunit]
    apply sub_nonneg.mpr
    simpa only [compactAffineCenter, extendFiniteShift, dite_eq_right hm, dite_eq_right hq,
      Pi.add_apply, Pi.zero_apply, add_zero, ← Pi.sub_apply, hv'] using h
  have hedges : ∀ e ∈ supercellForwardEdges (L1 := 1) (L2 := 1) (L3 := 1) ξ₀, 0 ≤
      ∑ i, (((y.1 *ᵥ vec4Coordinates e.1) i) ^ 2 - vec4Coordinates e.1 i ^ 2) := by
    intro e he
    rcases he with ⟨p, k, rfl⟩ | ⟨p, k, hT, rfl⟩ | ⟨p, k, hO, rfl⟩
    · exact hocc (0, stepIntraZ m k) (hfar _ (by
        fin_cases k <;> dsimp [stepIntraZ, m] <;> omega))
        (hi k) (intraContacts k) (centerByBasis_stepIntra ξ 0 m k) (intraContacts_unit k)
    · exact hocc (1, stepInterTZ m k) (hfar _ (by
        fin_cases k <;> dsimp [stepInterTZ, m] <;> omega))
        (hTpatch k) (interContactsT k) (centerByBasis_stepInterT ξ (n := 0) hT m k) (interContactsT_unit k)
    · exact hocc (1, stepInterOZ m k) (hfar _ (by
        fin_cases k <;> dsimp [stepInterOZ, m] <;> omega))
        (hOpatch k) (interContactsO k) (centerByBasis_stepInterO ξ (n := 0) hO m k) (interContactsO_unit k)
  obtain ⟨hG, hdet, _⟩ := hy hvol (fun e he => by
    simpa [f] using hedges e he)
  exact ⟨hG, hdet⟩


private theorem sqLength_mulVec_of_gram_one (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : Aᵀ * A = 1) (v : Fin 4 → ℝ) :
    (∑ i, (A *ᵥ v) i ^ 2) = ∑ i, v i ^ 2 := by
  have h : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  rw [hA, Matrix.one_mulVec] at h
  simpa only [dotProduct, pow_two] using h.symm

private def chainPrev (p : StackLabel) : Fin 4 → StackLabel :=
  ![(p.1, p.2.1 - 1, p.2.2.1, p.2.2.2),
    (p.1, p.2.1, p.2.2.1 - 1, p.2.2.2),
    (p.1, p.2.1, p.2.2.1, p.2.2.2 - 1),
    (p.1 - 1, p.2)]

private theorem chainPrev_step (p : StackLabel) (k : Fin 4) :
    chainPrev (chainStep p k) k = p := by
  rcases p with ⟨a, b, c, d⟩
  fin_cases k <;> simp [chainPrev, chainStep, stepIntraZ]

private def chainCollar (S : Finset StackLabel) : Finset StackLabel :=
  S ∪ (Finset.univ : Finset (Fin 4)).biUnion fun k =>
    (S.image fun p => chainStep p k) ∪ (S.image fun p => chainPrev p k)

private theorem chain_mem_chainCollar (S : Finset StackLabel) (p : StackLabel) (k : Fin 4)
    (hp : p ∈ S ∨ chainStep p k ∈ S) :
    p ∈ chainCollar S ∧ chainStep p k ∈ chainCollar S := by
  rcases hp with hp | hq
  · exact ⟨Finset.mem_union_left _ hp, Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ <|
        Finset.mem_image_of_mem _ hp⟩⟩
  · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
      Finset.mem_union_right _ ?_⟩), Finset.mem_union_left _ hq⟩
    exact Finset.mem_image.mpr ⟨_, hq, chainPrev_step p k⟩

/-- Finite test sites: the free centers, their chain neighbors, and a patch of
one interface just past an upper bound on the first horizontal index. -/
def compactAffineTestWindow (S : Finset StackLabel) (B : ℤ) : Finset StackLabel :=
  chainCollar S ∪ affineContactPatch (B + 2, 0, 0)

theorem subset_compactAffineTestWindow (S : Finset StackLabel) (B : ℤ) :
    S ⊆ compactAffineTestWindow S B :=
  fun _ hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)

/-- A finite contact window with an affinely imposed collar suffices for local rigidity. -/
theorem compactAffine_rigid_on_testWindow (ξ : ℤ → LayerType) (S : Finset StackLabel)
    (B : ℤ) (hB : ∀ p ∈ S, p.2.1 ≤ B) :
    ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0),
      y.1.det ≤ 1 → CompactAffineWindowNonoverlap ξ (compactAffineTestWindow S B) y →
        y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 ∧ y.2 = 0 := by
  have hpatch := compactAffine_rotation_on_patch ξ S B hB
  obtain ⟨ε, hε, hisol⟩ := finiteSupport_local_jamming_on_chains ξ S
  let pull (y : CompactAffineParameters S) (p : S) : Fin 4 → ℝ :=
    y.1ᵀ *ᵥ y.2 p
  have hcont : Continuous pull := by
    apply continuous_pi
    intro p
    exact continuous_fst.matrix_transpose.matrix_mulVec ((continuous_apply p).comp continuous_snd)
  have hzero : pull (1, 0) = 0 := by
    funext p
    simp [pull]
  have hsmall : ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0), ‖pull y‖ < ε :=
    hcont.continuousAt.norm.eventually_lt (continuousAt_const (y := ε)) (by simpa [hzero])
  filter_upwards [hpatch, hsmall] with y hrot hsmall hvol hsep
  obtain ⟨hG, hdet⟩ := hrot hvol (fun p hp q hq hpq =>
    hsep p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq) hpq)
  have hG' : y.1 * y.1ᵀ = 1 := mul_eq_one_comm.mp hG
  have hmap (p : StackLabel) :
      y.1 *ᵥ (vec4Coordinates (centerByBasis ξ p.1 p.2) + extendFiniteShift S (pull y) p) =
        compactAffineCenter ξ y p := by
    rw [Matrix.mulVec_add]
    by_cases hp : p ∈ S
    · simp only [compactAffineCenter, extendFiniteShift, dite_eq_left hp, pull]
      rw [Matrix.mulVec_mulVec, hG', Matrix.one_mulVec]
    · simp [compactAffineCenter, extendFiniteShift, hp]
  have hz := hisol (pull y) hsmall (by
    intro p k q hinc
    obtain ⟨hpW, hqW⟩ := chain_mem_chainCollar S p k hinc
    let P := vec4Coordinates (centerByBasis ξ p.1 p.2) + extendFiniteShift S (pull y) p
    let Q := vec4Coordinates (centerByBasis ξ q.1 q.2) + extendFiniteShift S (pull y) q
    have he : y.1 *ᵥ (Q - P) = compactAffineCenter ξ y q - compactAffineCenter ξ y p := by
      rw [Matrix.mulVec_sub, hmap q, hmap p]
    have hm := sqLength_mulVec_of_gram_one y.1 hG (Q - P)
    rw [he] at hm
    have h := hsep p (Finset.mem_union_left _ hpW) q (Finset.mem_union_left _ hqW)
      (chainStep_ne p k)
    change 1 ≤ ∑ i, (compactAffineCenter ξ y q - compactAffineCenter ξ y p) i ^ 2 at h
    rw [hm] at h
    exact h)
  refine ⟨hG, hdet, ?_⟩
  funext p
  have h := congrArg (fun w : S → Fin 4 → ℝ => y.1 *ᵥ w p) hz
  change y.1 *ᵥ (y.1ᵀ *ᵥ y.2 p) = y.1 *ᵥ 0 at h
  rwa [Matrix.mulVec_mulVec, hG', Matrix.one_mulVec, Matrix.mulVec_zero] at h

/-- For every finite set of free centers there exists a finite rigid test window. -/
theorem exists_compactAffine_rigid_window (ξ : ℤ → LayerType) (S : Finset StackLabel) :
    ∃ W : Finset StackLabel, S ⊆ W ∧
      ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0),
        y.1.det ≤ 1 → CompactAffineWindowNonoverlap ξ W y →
          y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 ∧ y.2 = 0 := by
  let f (p : StackLabel) := p.2.1
  obtain ⟨B, hB⟩ := (S.finite_toSet.image f).bddAbove
  exact ⟨_, subset_compactAffineTestWindow S B,
    compactAffine_rigid_on_testWindow ξ S B fun p hp => hB ⟨p, hp, rfl⟩⟩

/-- Compact-affine local jamming as an immediate consequence of the finite-window test. -/
theorem compactAffine_local_jamming (ξ : ℤ → LayerType) (S : Finset StackLabel) :
    ∀ᶠ y : CompactAffineParameters S in 𝓝 (1, 0),
      y.1.det ≤ 1 → CompactAffineNonoverlap ξ y →
      y.1ᵀ * y.1 = 1 ∧ y.1.det = 1 ∧ y.2 = 0 := by
  obtain ⟨W, _, hW⟩ := exists_compactAffine_rigid_window ξ S
  filter_upwards [hW] with y hy hvol hsep
  exact hy hvol fun p _ q _ hpq => hsep p q hpq

end FiniteAffineJamming
