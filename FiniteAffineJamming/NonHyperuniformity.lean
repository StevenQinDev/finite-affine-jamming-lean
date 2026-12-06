-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.Geometry

/-! Bernoulli layer fluctuations and predictable orthogonality for the finite-window variance bound. -/

noncomputable section

namespace FiniteAffineJamming

abbrev Hypercube (N : ℕ) := Fin N → Bool

/-- Exact expectation under the uniform symmetric Bernoulli(1/2) product measure on `Fin N → Bool`. -/
def bernoulliMean (N : ℕ) (X : Hypercube N → ℝ) : ℝ :=
  ((Finset.univ : Finset (Hypercube N)).sum X) / (2 : ℝ) ^ N

/-- Exact variance under `bernoulliMean N`. -/
def bernoulliVar (N : ℕ) (X : Hypercube N → ℝ) : ℝ :=
  let m := bernoulliMean N X
  bernoulliMean N (fun ω => (X ω - m) ^ 2)

lemma bernoulliMean_const (N : ℕ) (c : ℝ) : bernoulliMean N (fun _ => c) = c := by
  unfold bernoulliMean
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  have hne : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hne]

lemma bernoulliMean_add (N : ℕ) (X Y : Hypercube N → ℝ) :
    bernoulliMean N (fun ω => X ω + Y ω) = bernoulliMean N X + bernoulliMean N Y := by
  unfold bernoulliMean
  rw [Finset.sum_add_distrib, add_div]

lemma bernoulliMean_sub (N : ℕ) (X Y : Hypercube N → ℝ) :
    bernoulliMean N (fun ω => X ω - Y ω) = bernoulliMean N X - bernoulliMean N Y := by
  unfold bernoulliMean
  rw [Finset.sum_sub_distrib, sub_div]

lemma bernoulliMean_mul_const (N : ℕ) (c : ℝ) (X : Hypercube N → ℝ) :
    bernoulliMean N (fun ω => c * X ω) = c * bernoulliMean N X := by
  unfold bernoulliMean
  rw [← Finset.mul_sum, mul_div_assoc]

lemma bernoulliMean_nonneg (N : ℕ) {X : Hypercube N → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ bernoulliMean N X := by
  unfold bernoulliMean
  have hsum : 0 ≤ (Finset.univ : Finset (Hypercube N)).sum X := Finset.sum_nonneg (fun ω _ => h ω)
  positivity

lemma bernoulliMean_mono (N : ℕ) {X Y : Hypercube N → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    bernoulliMean N X ≤ bernoulliMean N Y := by
  have h0 : 0 ≤ bernoulliMean N (fun ω => Y ω - X ω) := bernoulliMean_nonneg N (fun ω => sub_nonneg.mpr (h ω))
  rw [bernoulliMean_sub] at h0
  exact sub_nonneg.mp h0

/-- Variance identity: `Var(X) = E[X²] - (E[X])²`, and if `E[X] = 0`, `Var(X) = E[X²]`. -/
lemma bernoulliVar_eq_mean_sq_sub (N : ℕ) (X : Hypercube N → ℝ) :
    bernoulliVar N X = bernoulliMean N (fun ω => X ω ^ 2) - (bernoulliMean N X) ^ 2 := by
  unfold bernoulliVar
  dsimp
  have hexp : ∀ ω, (X ω - bernoulliMean N X) ^ 2 =
      X ω ^ 2 - 2 * bernoulliMean N X * X ω + (bernoulliMean N X) ^ 2 := fun _ => by ring
  simp_rw [hexp]
  rw [bernoulliMean_add, bernoulliMean_sub, bernoulliMean_const]
  have hmid : bernoulliMean N (fun ω => 2 * bernoulliMean N X * X ω) =
      2 * (bernoulliMean N X) ^ 2 := by
    rw [bernoulliMean_mul_const]
    ring
  rw [hmid]
  ring

/-- An additive perturbation costs at most its second moment in the factor-two variance bound. -/
lemma var_add_perturbation_ge (N : ℕ) (D R : Hypercube N → ℝ) :
    bernoulliVar N (fun ω => D ω + R ω) ≥
      (1 / 2 : ℝ) * bernoulliVar N D - bernoulliMean N (fun ω => R ω ^ 2) := by
  let D0 := fun ω => D ω - bernoulliMean N D
  let R0 := fun ω => R ω - bernoulliMean N R
  have hpt : ∀ ω, (D0 ω + R0 ω) ^ 2 ≥ (1 / 2 : ℝ) * D0 ω ^ 2 - R0 ω ^ 2 := by
    intro ω
    have : 0 ≤ ((1 / 2 : ℝ) * D0 ω + R0 ω) ^ 2 * 2 := by positivity
    nlinarith
  have hmean_ge := bernoulliMean_mono N hpt
  rw [bernoulliMean_sub, bernoulliMean_mul_const] at hmean_ge
  have hvar_sum : bernoulliVar N (fun ω => D ω + R ω) = bernoulliMean N (fun ω => (D0 ω + R0 ω) ^ 2) := by
    unfold bernoulliVar
    dsimp only []
    rw [bernoulliMean_add]
    refine congrArg (bernoulliMean N) (funext fun ω => ?_)
    dsimp [D0, R0]; ring
  have hvar_D : bernoulliVar N D = bernoulliMean N (fun ω => D0 ω ^ 2) := rfl
  have hvar_R_le : bernoulliMean N (fun ω => R0 ω ^ 2) ≤ bernoulliMean N (fun ω => R ω ^ 2) := by
    have hv := bernoulliVar_eq_mean_sq_sub N R
    have hvr : bernoulliVar N R = bernoulliMean N (fun ω => R0 ω ^ 2) := rfl
    rw [hvr] at hv
    nlinarith [sq_nonneg (bernoulliMean N R)]
  linarith

/-- Flipping coordinate `k : Fin N` on `Hypercube N` is an involution hence a bijection. -/
def flipBit {N : ℕ} (k : Fin N) (ω : Hypercube N) : Hypercube N :=
  Function.update ω k (!ω k)

def flipBitEquiv (N : ℕ) (k : Fin N) : Hypercube N ≃ Hypercube N where
  toFun := flipBit k
  invFun := flipBit k
  left_inv ω := by
    ext j; unfold flipBit
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  right_inv ω := by
    ext j; unfold flipBit
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

/-- Rademacher sign `ε_k(ω) = +1` if `ω k = true`, `-1` if `ω k = false`. -/
def rademacher {N : ℕ} (k : Fin N) (ω : Hypercube N) : ℝ :=
  if ω k then 1 else -1

lemma rademacher_sq {N : ℕ} (k : Fin N) (ω : Hypercube N) : rademacher k ω ^ 2 = 1 := by
  unfold rademacher; cases ω k <;> norm_num

lemma rademacher_flip_self {N : ℕ} (k : Fin N) (ω : Hypercube N) :
    rademacher k (flipBit k ω) = - rademacher k ω := by
  unfold rademacher flipBit
  rw [Function.update_self]
  cases ω k <;> norm_num

lemma rademacher_flip_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (ω : Hypercube N) :
    rademacher j (flipBit k ω) = rademacher j ω := by
  unfold rademacher flipBit
  simp [hjk]

/-- A function `A : Hypercube N → ℝ` is **predictable at step `k`** if flipping any bit `m ≥ k`
does not change `A ω` (i.e., `A` depends only on bits `< k`). -/
def IsPredictableAt {N : ℕ} (k : Fin N) (A : Hypercube N → ℝ) : Prop :=
  ∀ (m : Fin N), k ≤ m → ∀ ω : Hypercube N, A (flipBit m ω) = A ω

/-- Key involution lemma: if `F (flipBit k ω) = - F ω` for all `ω`, then `bernoulliMean N F = 0`. -/
lemma bernoulliMean_eq_zero_of_odd_flip {N : ℕ} (k : Fin N) {F : Hypercube N → ℝ}
    (hodd : ∀ ω, F (flipBit k ω) = - F ω) : bernoulliMean N F = 0 := by
  unfold bernoulliMean
  have hsum : (Finset.univ : Finset (Hypercube N)).sum F =
      (Finset.univ : Finset (Hypercube N)).sum (fun ω => F (flipBitEquiv N k ω)) :=
    (Equiv.sum_comp (flipBitEquiv N k) F).symm
  have hneg : (Finset.univ : Finset (Hypercube N)).sum (fun ω => F (flipBitEquiv N k ω)) =
      - (Finset.univ : Finset (Hypercube N)).sum F := by
    change (Finset.univ : Finset (Hypercube N)).sum (fun ω => F (flipBit k ω)) = _
    simp_rw [hodd, Finset.sum_neg_distrib]
  have hs0 : (Finset.univ : Finset (Hypercube N)).sum F = 0 := by linarith
  rw [hs0, zero_div]

/-- Predictable terms have zero mean when multiplied by `rademacher k`: `E[ε_k * A_k] = 0`. -/
lemma bernoulliMean_rademacher_mul_predictable {N : ℕ} (k : Fin N) {A : Hypercube N → ℝ}
    (hA : IsPredictableAt k A) :
    bernoulliMean N (fun ω => rademacher k ω * A ω) = 0 := by
  refine bernoulliMean_eq_zero_of_odd_flip k (fun ω => ?_)
  rw [rademacher_flip_self k ω, hA k le_rfl ω]
  ring

/-- Cross-term orthogonality: for `j < k`, if `A` is predictable at `j` and `B` is predictable at `k`,
then `E[(ε_j A) * (ε_k B)] = 0`. -/
lemma bernoulliMean_cross_zero {N : ℕ} {j k : Fin N} (hjk : j < k)
    {A B : Hypercube N → ℝ} (hA : IsPredictableAt j A) (hB : IsPredictableAt k B) :
    bernoulliMean N (fun ω => (rademacher j ω * A ω) * (rademacher k ω * B ω)) = 0 := by
  refine bernoulliMean_eq_zero_of_odd_flip k (fun ω => ?_)
  rw [rademacher_flip_self k ω, rademacher_flip_ne (ne_of_lt hjk) ω,
      hA k (le_of_lt hjk) ω, hB k le_rfl ω]
  ring

/-- **Exact Predictable Orthogonality Theorem on `Hypercube N`**:
If for every `k : Fin N`, `A k` depends only on coordinates `< k`, then:
* `bernoulliMean N (∑ k, ε_k * A_k) = 0`, and
* `bernoulliVar N (∑ k, ε_k * A_k) = ∑ k, bernoulliMean N ((A k)²)`. -/
theorem predictable_rademacher_var (N : ℕ) (A : Fin N → Hypercube N → ℝ)
    (hpred : ∀ k : Fin N, IsPredictableAt k (A k)) :
    bernoulliMean N (fun ω => (Finset.univ : Finset (Fin N)).sum (fun k => rademacher k ω * A k ω)) = 0 ∧
    bernoulliVar N (fun ω => (Finset.univ : Finset (Fin N)).sum (fun k => rademacher k ω * A k ω)) =
      (Finset.univ : Finset (Fin N)).sum (fun k => bernoulliMean N (fun ω => (A k ω) ^ 2)) := by
  let S := fun ω : Hypercube N => (Finset.univ : Finset (Fin N)).sum (fun k => rademacher k ω * A k ω)
  have hmean0 : bernoulliMean N S = 0 := by
    unfold bernoulliMean
    dsimp [S]
    rw [Finset.sum_comm]
    have hk0 : ∀ k : Fin N, (Finset.univ : Finset (Hypercube N)).sum (fun ω => rademacher k ω * A k ω) = 0 := by
      intro k
      have hm := bernoulliMean_rademacher_mul_predictable k (hpred k)
      unfold bernoulliMean at hm
      have hp : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      exact (div_eq_zero_iff.mp hm).resolve_right hp
    simp_rw [hk0, Finset.sum_const_zero, zero_div]
  refine ⟨hmean0, ?_⟩
  rw [bernoulliVar_eq_mean_sq_sub, hmean0]
  have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0sq, sub_zero]
  -- Expand `(∑ k, u_k)² = ∑ j, ∑ k, u_j * u_k`.
  have hexp : ∀ ω : Hypercube N, S ω ^ 2 =
      (Finset.univ : Finset (Fin N)).sum (fun j =>
        (Finset.univ : Finset (Fin N)).sum (fun k =>
          (rademacher j ω * A j ω) * (rademacher k ω * A k ω))) := by
    intro ω
    dsimp [S]
    rw [sq, Finset.sum_mul]
    congr 1; ext j
    rw [Finset.mul_sum]
  unfold bernoulliMean
  rw [Finset.sum_congr rfl (fun ω _ => hexp ω)]
  have hreord : ((Finset.univ : Finset (Hypercube N)).sum (fun ω =>
      (Finset.univ : Finset (Fin N)).sum (fun j =>
        (Finset.univ : Finset (Fin N)).sum (fun k =>
          (rademacher j ω * A j ω) * (rademacher k ω * A k ω))))) / (2 : ℝ) ^ N =
      (Finset.univ : Finset (Fin N)).sum (fun j =>
        (Finset.univ : Finset (Fin N)).sum (fun k =>
          ((Finset.univ : Finset (Hypercube N)).sum (fun ω =>
            (rademacher j ω * A j ω) * (rademacher k ω * A k ω))) / (2 : ℝ) ^ N)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hreord]
  have hinner : ∀ j : Fin N,
      (Finset.univ : Finset (Fin N)).sum (fun k =>
        ((Finset.univ : Finset (Hypercube N)).sum (fun ω =>
          (rademacher j ω * A j ω) * (rademacher k ω * A k ω))) / (2 : ℝ) ^ N)
      = ((Finset.univ : Finset (Hypercube N)).sum (fun ω => (A j ω) ^ 2)) / (2 : ℝ) ^ N := by
    intro j
    have hjk_eval : ∀ k : Fin N,
        ((Finset.univ : Finset (Hypercube N)).sum (fun ω =>
          (rademacher j ω * A j ω) * (rademacher k ω * A k ω))) / (2 : ℝ) ^ N =
        if k = j then ((Finset.univ : Finset (Hypercube N)).sum (fun ω => (A j ω) ^ 2)) / (2 : ℝ) ^ N
        else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl]
        congr 2; ext ω
        have hsq := rademacher_sq k ω
        calc (rademacher k ω * A k ω) * (rademacher k ω * A k ω)
            = (rademacher k ω ^ 2) * (A k ω ^ 2) := by ring
          _ = A k ω ^ 2 := by rw [hsq, one_mul]
      · rw [ite_eq_right hkj]
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hc := bernoulliMean_cross_zero hlt (hpred k) (hpred j)
          unfold bernoulliMean at hc
          have hcomm : (fun ω => (rademacher j ω * A j ω) * (rademacher k ω * A k ω)) =
              (fun ω => (rademacher k ω * A k ω) * (rademacher j ω * A j ω)) :=
            funext fun _ => by ring
          rw [hcomm]
          exact hc
        · have hc := bernoulliMean_cross_zero hgt (hpred j) (hpred k)
          exact hc
    simp_rw [hjk_eval]
    simp
  exact Finset.sum_congr rfl (fun j _ => hinner j)

/-!
## Random Layer Heights, Spherical Section Kernel, Lipschitz Quadrature, and Ω(R^7) Theorem
-/

def meanGap : ℝ := (layerHeight .T + layerHeight .O) / 2
def halfDiffGap : ℝ := (layerHeight .T - layerHeight .O) / 2

lemma meanGap_pos : 0 < meanGap := by
  unfold meanGap; linarith [layerHeight_pos .T, layerHeight_pos .O]

lemma halfDiffGap_pos : 0 < halfDiffGap := by
  unfold halfDiffGap
  have hh_lt : layerHeight .O < layerHeight .T := by
    unfold layerHeight; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Step gap `X_k(ω) = μ + σ_h * ε_k(ω)` equals `h_T` when `ω k = true` and `h_O` when `ω k = false`. -/
def sampleGap {N : ℕ} (k : Fin N) (ω : Hypercube N) : ℝ :=
  meanGap + halfDiffGap * rademacher k ω

lemma sampleGap_bounds {N : ℕ} (k : Fin N) (ω : Hypercube N) :
    layerHeight .O ≤ sampleGap k ω ∧ sampleGap k ω ≤ layerHeight .T := by
  unfold sampleGap meanGap halfDiffGap rademacher
  have hh_lt : layerHeight .O ≤ layerHeight .T := by
    unfold layerHeight; exact Real.sqrt_le_sqrt (by norm_num)
  cases ω k <;> simp <;> constructor <;> linarith

/-- Sample layer height `Z_k(ω) = ∑_{j < k} X_j(ω)` for `k ≤ N` (`Z_0 = 0`). -/
def sampleZ {N : ℕ} (ω : Hypercube N) (k : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin N)).filter (fun j => j.val < k)).sum (fun j => sampleGap j ω)

lemma sampleZ_zero {N : ℕ} (ω : Hypercube N) : sampleZ ω 0 = 0 := by
  unfold sampleZ; simp

lemma sampleZ_succ {N : ℕ} (ω : Hypercube N) (k : Fin N) :
    sampleZ ω (k.val + 1) = sampleZ ω k.val + sampleGap k ω := by
  unfold sampleZ
  have hfilt : (Finset.univ : Finset (Fin N)).filter (fun j => j.val < k.val + 1) =
      insert k ((Finset.univ : Finset (Fin N)).filter (fun j => j.val < k.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases heq : j.val = k.val
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | hj) <;> omega
  rw [hfilt, Finset.sum_insert]
  · ring
  · simp

lemma sampleZ_predictable {N : ℕ} (k : Fin N) (g : ℝ → ℝ) :
    IsPredictableAt k (fun ω => g (sampleZ ω k.val)) := by
  intro m hkm ω
  refine congrArg g ?_
  unfold sampleZ
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hjm : j ≠ m := by
    intro heq; subst heq
    have : k.val ≤ j.val := hkm
    omega
  unfold sampleGap
  rw [rademacher_flip_ne hjm ω]

/-- Unscaled 3D spherical cross-section weight `ballSliceRaw R z = (max 0 (R² - (z - R)²))^(3/2)`
of a 4D ball of radius `R` centered at height `z = R`. We prove its exact `3 * R²`-Lipschitz
regularity directly via the elementary algebraic inequality
`|a √a - b √b| ≤ (3/2) * √M * |a - b|` for `0 ≤ a, b ≤ M`. -/
def ballSliceRaw (R z : ℝ) : ℝ :=
  let u := max 0 (R ^ 2 - (z - R) ^ 2)
  u * Real.sqrt u

/-- Conditional horizontal-phase-averaged 3D FCC slice prefactor `4 * π * √2 / 3`, and finite-horizon
anchored layer-sum proxy `windowLayerSum N R` on `Hypercube N` (summing from `sampleZ ω 0 = 0`). -/
def sectionConst : ℝ := 4 * Real.pi * Real.sqrt 2 / 3

lemma sectionConst_pos : 0 < sectionConst := by
  unfold sectionConst
  have := Real.pi_pos
  have := sqrt_two_pos
  positivity

def windowLayerSum (N : ℕ) (R : ℝ) (ω : Hypercube N) : ℝ :=
  sectionConst * (Finset.univ : Finset (Fin N)).sum (fun k => ballSliceRaw R (sampleZ ω k.val))

/-- Elementary algebraic Lipschitz lemma for `u ↦ u * √u`:
For `0 ≤ a ≤ M` and `0 ≤ b ≤ M` (`M ≥ 0`), `|a * √a - b * √b| ≤ (3 / 2) * √M * |a - b|`. -/
lemma mul_sqrt_lipschitz {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a * Real.sqrt a - b * Real.sqrt b| ≤ (3 / 2 : ℝ) * Real.sqrt M * |a - b| := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let m := Real.sqrt M
  have hx0 : 0 ≤ x := Real.sqrt_nonneg a
  have hy0 : 0 ≤ y := Real.sqrt_nonneg b
  have hm0 : 0 ≤ m := Real.sqrt_nonneg M
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha0
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb0
  have hxm : x ≤ m := Real.sqrt_le_sqrt haM
  have hym : y ≤ m := Real.sqrt_le_sqrt hbM
  have hcube : a * Real.sqrt a - b * Real.sqrt b = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
    have hxa : a * Real.sqrt a = x ^ 3 := by
      calc a * Real.sqrt a = x ^ 2 * x := by rw [hx2]
        _ = x ^ 3 := by ring
    have hyb : b * Real.sqrt b = y ^ 3 := by
      calc b * Real.sqrt b = y ^ 2 * y := by rw [hy2]
        _ = y ^ 3 := by ring
    rw [hxa, hyb]; ring
  have hdiff : a - b = (x - y) * (x + y) := by rw [← hx2, ← hy2]; ring
  rw [hcube, hdiff, abs_mul, abs_mul]
  have hpos1 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
  have hpos2 : 0 ≤ x + y := by positivity
  rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
  -- Suffices to show `x² + x y + y² ≤ (3/2) * m * (x + y)` for `0 ≤ x, y ≤ m`.
  -- Proof: `x² ≤ m x`, `y² ≤ m y`, and `2 x y ≤ x² + y² ≤ m (x + y)` => `x y ≤ (1/2) m (x + y)`.
  have hbound : x ^ 2 + x * y + y ^ 2 ≤ (3 / 2 : ℝ) * m * (x + y) := by
    have hx_le : x ^ 2 ≤ m * x := by nlinarith
    have hy_le : y ^ 2 ≤ m * y := by nlinarith
    have hxy_le : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith
  have habs_nn : 0 ≤ |x - y| := abs_nonneg _
  calc |x - y| * (x ^ 2 + x * y + y ^ 2)
      ≤ |x - y| * ((3 / 2 : ℝ) * m * (x + y)) := mul_le_mul_of_nonneg_left hbound habs_nn
    _ = (3 / 2 : ℝ) * m * (|x - y| * (x + y)) := by ring

/-- Global Lipschitz bound on `ballSliceRaw R`:
For `R ≥ 0` and all `z₁, z₂ ∈ ℝ`, `|ballSliceRaw R z₁ - ballSliceRaw R z₂| ≤ 3 * R² * |z₁ - z₂|`. -/
theorem ballSliceRaw_lipschitz {R : ℝ} (hR : 0 ≤ R) (z1 z2 : ℝ) :
    |ballSliceRaw R z1 - ballSliceRaw R z2| ≤ 3 * R ^ 2 * |z1 - z2| := by
  let u1 := max 0 (R ^ 2 - (z1 - R) ^ 2)
  let u2 := max 0 (R ^ 2 - (z2 - R) ^ 2)
  have hu1_0 : 0 ≤ u1 := le_max_left _ _
  have hu2_0 : 0 ≤ u2 := le_max_left _ _
  have hu1_M : u1 ≤ R ^ 2 := max_le (sq_nonneg R) (by nlinarith [sq_nonneg (z1 - R)])
  have hu2_M : u2 ≤ R ^ 2 := max_le (sq_nonneg R) (by nlinarith [sq_nonneg (z2 - R)])
  have hstep1 := mul_sqrt_lipschitz hu1_0 hu2_0 hu1_M hu2_M
  have hsqrtR : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR
  rw [hsqrtR] at hstep1
  -- If both `z1` and `z2` lie outside `[0, 2R]`, both `u1 = 0` and `u2 = 0`.
  by_cases hout : R ^ 2 - (z1 - R) ^ 2 ≤ 0 ∧ R ^ 2 - (z2 - R) ^ 2 ≤ 0
  · have hu1z : u1 = 0 := max_eq_left hout.1
    have hu2z : u2 = 0 := max_eq_left hout.2
    unfold ballSliceRaw; dsimp
    change |u1 * Real.sqrt u1 - u2 * Real.sqrt u2| ≤ _
    rw [hu1z, hu2z, zero_mul, sub_self, abs_zero]
    positivity
  · -- Clipping to [0, 2R] preserves the slice weight and contracts distances.
    let c1 := min (2 * R) (max 0 z1)
    let c2 := min (2 * R) (max 0 z2)
    have hclip_eq : ∀ z : ℝ, R ^ 2 - (min (2 * R) (max 0 z) - R) ^ 2 ≥ 0 ∧
        max 0 (R ^ 2 - (z - R) ^ 2) = R ^ 2 - (min (2 * R) (max 0 z) - R) ^ 2 := by
      intro z
      by_cases hz0 : z < 0
      · have hm0 : max 0 z = 0 := max_eq_left (le_of_lt hz0)
        have hmin : min (2 * R) 0 = 0 := min_eq_right (by linarith)
        rw [hm0, hmin]
        have hneg : R ^ 2 - (z - R) ^ 2 ≤ 0 := by nlinarith
        refine ⟨by rw [zero_sub, neg_sq, sub_self], ?_⟩
        rw [max_eq_left hneg]; ring
      · push Not at hz0
        have hm0 : max 0 z = z := max_eq_right hz0
        rw [hm0]
        by_cases hz2 : 2 * R < z
        · have hmin : min (2 * R) z = 2 * R := min_eq_left (le_of_lt hz2)
          rw [hmin]
          have hneg : R ^ 2 - (z - R) ^ 2 ≤ 0 := by nlinarith
          refine ⟨by rw [show 2 * R - R = R by ring, sub_self], ?_⟩
          rw [max_eq_left hneg]; ring
        · push Not at hz2
          have hmin : min (2 * R) z = z := min_eq_right hz2
          rw [hmin]
          have hpos : 0 ≤ R ^ 2 - (z - R) ^ 2 := by nlinarith
          exact ⟨hpos, max_eq_right hpos⟩
    have hc1_bounds : 0 ≤ c1 ∧ c1 ≤ 2 * R := by
      dsimp [c1]
      exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    have hc2_bounds : 0 ≤ c2 ∧ c2 ≤ 2 * R := by
      dsimp [c2]
      exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    have hclip_lip : |c1 - c2| ≤ |z1 - z2| := by
      -- First `|max 0 z1 - max 0 z2| ≤ |z1 - z2|`, then `|min (2R) m1 - min (2R) m2| ≤ |m1 - m2|`.
      let m1 := max 0 z1
      let m2 := max 0 z2
      have hm_lip : |m1 - m2| ≤ |z1 - z2| := by
        dsimp [m1, m2]
        rcases le_total 0 z1 with h1 | h1 <;> rcases le_total 0 z2 with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_le]
          have := le_abs_self (z1 - z2); have := neg_le_abs (z1 - z2)
          constructor <;> linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_le]
          have := le_abs_self (z1 - z2); have := neg_le_abs (z1 - z2)
          constructor <;> linarith
        · rw [max_eq_left h1, max_eq_left h2]; simp
      have hc_lip : |c1 - c2| ≤ |m1 - m2| := by
        dsimp [c1, c2, m1, m2]
        rcases le_total (2 * R) (max 0 z1) with g1 | g1 <;> rcases le_total (2 * R) (max 0 z2) with g2 | g2
        · rw [min_eq_left g1, min_eq_left g2]; simp
        · rw [min_eq_left g1, min_eq_right g2, abs_le]
          have := le_abs_self (max 0 z1 - max 0 z2); have := neg_le_abs (max 0 z1 - max 0 z2)
          constructor <;> linarith
        · rw [min_eq_right g1, min_eq_left g2, abs_le]
          have := le_abs_self (max 0 z1 - max 0 z2); have := neg_le_abs (max 0 z1 - max 0 z2)
          constructor <;> linarith
        · rw [min_eq_right g1, min_eq_right g2]
      exact le_trans hc_lip hm_lip
    have hu1_c : u1 = R ^ 2 - (c1 - R) ^ 2 := (hclip_eq z1).2
    have hu2_c : u2 = R ^ 2 - (c2 - R) ^ 2 := (hclip_eq z2).2
    have hu_diff : |u1 - u2| ≤ 2 * R * |c1 - c2| := by
      rw [hu1_c, hu2_c]
      have hfac : (R ^ 2 - (c1 - R) ^ 2) - (R ^ 2 - (c2 - R) ^ 2) =
          -(c1 - c2) * ((c1 - R) + (c2 - R)) := by ring
      rw [hfac, abs_mul, abs_neg]
      have hsum_abs : |(c1 - R) + (c2 - R)| ≤ 2 * R := by
        rw [abs_le]; constructor <;> linarith [hc1_bounds.1, hc1_bounds.2, hc2_bounds.1, hc2_bounds.2]
      calc |c1 - c2| * |(c1 - R) + (c2 - R)|
          ≤ |c1 - c2| * (2 * R) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
        _ = 2 * R * |c1 - c2| := by ring
    unfold ballSliceRaw
    change |u1 * Real.sqrt u1 - u2 * Real.sqrt u2| ≤ _
    calc |u1 * Real.sqrt u1 - u2 * Real.sqrt u2|
        ≤ (3 / 2 : ℝ) * R * |u1 - u2| := hstep1
      _ ≤ (3 / 2 : ℝ) * R * (2 * R * |c1 - c2|) :=
          mul_le_mul_of_nonneg_left hu_diff (by positivity)
      _ = 3 * R ^ 2 * |c1 - c2| := by ring
      _ ≤ 3 * R ^ 2 * |z1 - z2| :=
          mul_le_mul_of_nonneg_left hclip_lip (by positivity)

/-- Lower bound of `ballSliceRaw R z` on the core interval `[R / 2, 3 * R / 2]`:
`ballSliceRaw R z ≥ (3 * √3 / 8) * R³`, so `ballSliceRaw R z ^ 2 ≥ (27 / 64) * R⁶`. -/
lemma ballSliceRaw_sq_ge_on_core {R z : ℝ} (_hR : 0 ≤ R)
    (hlo : R / 2 ≤ z) (hhi : z ≤ 3 * R / 2) :
    (27 / 64 : ℝ) * R ^ 6 ≤ (ballSliceRaw R z) ^ 2 := by
  unfold ballSliceRaw
  dsimp
  have hsub : (3 / 4 : ℝ) * R ^ 2 ≤ R ^ 2 - (z - R) ^ 2 := by
    have h1 : - (R / 2) ≤ z - R := by linarith
    have h2 : z - R ≤ R / 2 := by linarith
    have hsq : (z - R) ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' h1 h2
    nlinarith
  have hu_pos : 0 ≤ R ^ 2 - (z - R) ^ 2 := by nlinarith [sq_nonneg R]
  rw [max_eq_right hu_pos]
  have hpow3 : ((R ^ 2 - (z - R) ^ 2) * Real.sqrt (R ^ 2 - (z - R) ^ 2)) ^ 2 =
      (R ^ 2 - (z - R) ^ 2) ^ 3 := by
    calc ((R ^ 2 - (z - R) ^ 2) * Real.sqrt (R ^ 2 - (z - R) ^ 2)) ^ 2
        = (R ^ 2 - (z - R) ^ 2) ^ 2 * (Real.sqrt (R ^ 2 - (z - R) ^ 2) ^ 2) := by ring
      _ = (R ^ 2 - (z - R) ^ 2) ^ 2 * (R ^ 2 - (z - R) ^ 2) := by rw [Real.sq_sqrt hu_pos]
      _ = (R ^ 2 - (z - R) ^ 2) ^ 3 := by ring
  rw [hpow3]
  have hc0 : 0 ≤ (3 / 4 : ℝ) * R ^ 2 := by positivity
  calc (27 / 64 : ℝ) * R ^ 6
      = ((3 / 4 : ℝ) * R ^ 2) ^ 3 := by ring
    _ ≤ (R ^ 2 - (z - R) ^ 2) ^ 3 := pow_le_pow_left₀ hc0 hsub 3

end FiniteAffineJamming
