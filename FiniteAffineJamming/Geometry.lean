-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# 4D Layered FCC (`D₃`) Sphere Packing: Geometry & Non-Overlapping Theorem

This module formalizes the exact 4D layered sphere packing constructed over the 3D
face-centered cubic (`D₃` / FCC) lattice by alternating or choosing between
tetrahedral shallow holes (`T`, height `h_T = √(5/8)`) and octahedral deep holes
(`O`, height `h_O = √(1/2)`).

## Main Definitions & Theorems
* `FCCPoint`: Points `(i, j, k) ∈ ℤ³` with `Even (i + j + k)`, embedded into `ℝ³` with scale `1 / √2`.
* `LayerType`: The two rigid hole types `T` (tetrahedral) and `O` (octahedral).
* `sphereCenter ξ n p`: The 4D sphere center in `ℝ⁴` for any bi-infinite sequence `ξ : ℤ → LayerType`.
* `pairwise_non_overlapping`: **Theorem 1 (Non-Overlapping)** — Every pair of distinct sphere centers
  in `sphereCenter ξ` has squared Euclidean distance `≥ 1` (unit-diameter hard spheres).
-/

noncomputable section

namespace FiniteAffineJamming

/-- Tuple coordinates for algebraic computations in three and four dimensions. -/
abbrev Vec3 := ℝ × ℝ × ℝ
abbrev Vec4 := ℝ × ℝ × ℝ × ℝ

/-- Squared Euclidean distance on ℝ³. -/
def distSq3 (a b : Vec3) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2

/-- Squared Euclidean distance on ℝ⁴. -/
def distSq4 (a b : Vec4) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2.1 - b.2.2.1) ^ 2 + (a.2.2.2 - b.2.2.2) ^ 2

/-- Inner product on ℝ³. -/
def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Inner product on ℝ⁴. -/
def dot4 (u v : Vec4) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- Addition and subtraction on Vec3 and Vec4. -/
def add3 (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def sub3 (u v : Vec3) : Vec3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def sub4 (u v : Vec4) : Vec4 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

/-- Integer coordinates of the 3D `D₃` (FCC) lattice: `i + j + k` is even. -/
structure FCCPoint where
  i : ℤ
  j : ℤ
  k : ℤ
  even_sum : Even (i + j + k)
deriving DecidableEq

/-- Embedding of `FCCPoint` into ℝ³ with nearest-neighbor spacing 1: `(i, j, k) / √2`. -/
def fccEmbed (p : FCCPoint) : Vec3 :=
  ((p.i : ℝ) / Real.sqrt 2, (p.j : ℝ) / Real.sqrt 2, (p.k : ℝ) / Real.sqrt 2)

/-- The two hole types of a 3D FCC layer when stacking along the 4th dimension:
* `T`: Tetrahedral shallow hole, horizontal offset `(1,1,1)/(2√2)`, vertical spacing `√(5/8)`.
* `O`: Octahedral deep hole, horizontal offset `(1,0,0)/√2`, vertical spacing `√(1/2)`. -/
inductive LayerType
  | T
  | O
deriving DecidableEq, Repr

/-- Horizontal shift vector `t_ξ ∈ ℝ³` between layer `n` and layer `n + 1`. -/
def layerShift : LayerType → Vec3
  | .T => (1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2))
  | .O => (1 / Real.sqrt 2, 0, 0)

/-- Vertical layer spacing `h_ξ > 0` between layer `n` and layer `n + 1`. -/
def layerHeight : LayerType → ℝ
  | .T => Real.sqrt (5 / 8 : ℝ)
  | .O => Real.sqrt (1 / 2 : ℝ)

lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos

lemma layerHeight_sq_T : layerHeight .T ^ 2 = 5 / 8 := by
  unfold layerHeight
  exact Real.sq_sqrt (by norm_num)

lemma layerHeight_sq_O : layerHeight .O ^ 2 = 1 / 2 := by
  unfold layerHeight
  exact Real.sq_sqrt (by norm_num)

lemma layerHeight_pos (t : LayerType) : 0 < layerHeight t := by
  cases t <;> unfold layerHeight <;> exact Real.sqrt_pos.mpr (by norm_num)

lemma layerHeight_ge_inv_sqrt2 (t : LayerType) : Real.sqrt (1 / 2 : ℝ) ≤ layerHeight t := by
  cases t
  · unfold layerHeight
    exact Real.sqrt_le_sqrt (by norm_num)
  · unfold layerHeight
    exact le_rfl

lemma layerHeight_le_sqrt_five_eighths (t : LayerType) : layerHeight t ≤ Real.sqrt (5 / 8 : ℝ) := by
  cases t
  · unfold layerHeight
    exact le_rfl
  · unfold layerHeight
    exact Real.sqrt_le_sqrt (by norm_num)

theorem layerHeight_le_one (t : LayerType) : layerHeight t ≤ 1 :=
  (layerHeight_le_sqrt_five_eighths t).trans (by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) / 8 ≤ 1))

/-- Bi-infinite cumulative sum along `ℤ`, anchored to `0` at `n = 0`, satisfying
`cumReal f (n + 1) - cumReal f n = f n` for ALL `n : ℤ`. -/
def cumReal (f : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => (Finset.range n).sum (fun m => f (Int.ofNat m))
  | Int.negSucc n => - (Finset.range (n + 1)).sum (fun m => f (-(Int.ofNat m + 1)))

lemma cumReal_zero (f : ℤ → ℝ) : cumReal f 0 = 0 := by
  simp [cumReal]

lemma cumReal_succ (f : ℤ → ℝ) (n : ℤ) : cumReal f (n + 1) = cumReal f n + f n := by
  cases n with
  | ofNat m =>
    change cumReal f (Int.ofNat (m + 1)) = cumReal f (Int.ofNat m) + f (Int.ofNat m)
    simp [cumReal, Finset.sum_range_succ]
  | negSucc m =>
    cases m with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h1, cumReal_zero]
      simp [cumReal]
    | succ k =>
      have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [h1]
      simp only [cumReal, Finset.sum_range_succ]
      have hidx2 : (-(Int.ofNat (k + 1) + 1)) = Int.negSucc (k + 1) := rfl
      rw [hidx2]
      ring

/-- Cumulative horizontal shift `s_n ∈ ℝ³` for a layer sequence `ξ : ℤ → LayerType`. -/
def cumShift (ξ : ℤ → LayerType) (n : ℤ) : Vec3 :=
  ( cumReal (fun m => (layerShift (ξ m)).1) n,
    cumReal (fun m => (layerShift (ξ m)).2.1) n,
    cumReal (fun m => (layerShift (ξ m)).2.2) n )

/-- Cumulative vertical height `z_n ∈ ℝ` for a layer sequence `ξ : ℤ → LayerType`. -/
def cumHeight (ξ : ℤ → LayerType) (n : ℤ) : ℝ :=
  cumReal (fun m => layerHeight (ξ m)) n

lemma cumShift_succ (ξ : ℤ → LayerType) (n : ℤ) :
    cumShift ξ (n + 1) = add3 (cumShift ξ n) (layerShift (ξ n)) := by
  unfold cumShift add3
  ext <;> simp [cumReal_succ]

lemma cumHeight_succ (ξ : ℤ → LayerType) (n : ℤ) :
    cumHeight ξ (n + 1) = cumHeight ξ n + layerHeight (ξ n) := by
  unfold cumHeight
  exact cumReal_succ _ n

lemma cumHeight_neg_one (ξ : ℤ → LayerType) : cumHeight ξ (-1) = -layerHeight (ξ (-1)) := by
  have h := cumHeight_succ ξ (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, show cumHeight ξ 0 = 0 from cumReal_zero _] at h
  linarith only [h]

/-- 4D sphere center indexed by `(n, p) ∈ ℤ × FCCPoint`. -/
def sphereCenter (ξ : ℤ → LayerType) (n : ℤ) (p : FCCPoint) : Vec4 :=
  let s := cumShift ξ n
  let x := fccEmbed p
  (x.1 + s.1, x.2.1 + s.2.1, x.2.2 + s.2.2, cumHeight ξ n)

/-- Auxiliary integer arithmetic: any odd integer has square at least 1. -/
lemma odd_sq_ge_one (a : ℤ) : 1 ≤ (2 * a + 1) ^ 2 := by
  have hne : 2 * a + 1 ≠ 0 := by omega
  have hpos : 0 < (2 * a + 1) ^ 2 := sq_pos_of_ne_zero hne
  omega

/-- Auxiliary integer arithmetic: if three integers are not all zero and their sum is even,
the sum of their squares is at least 2. -/
lemma even_sum_sq_ge_two {a b c : ℤ} (heven : Even (a + b + c))
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases hne with ha | hb | hc
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      positivity
    · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      positivity
    · have : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      positivity
  -- a^2 ≡ a (mod 2), so a^2 + b^2 + c^2 is even.
  rcases heven with ⟨m, hm⟩
  have hpar : Even (a ^ 2 + b ^ 2 + c ^ 2) := by
    have ha2 : Even (a ^ 2 - a) := by
      rcases Int.even_or_odd a with ⟨ka, rfl⟩ | ⟨ka, rfl⟩
      · refine ⟨2 * ka ^ 2 - ka, ?_⟩; ring
      · refine ⟨2 * ka ^ 2 + ka, ?_⟩; ring
    have hb2 : Even (b ^ 2 - b) := by
      rcases Int.even_or_odd b with ⟨kb, rfl⟩ | ⟨kb, rfl⟩
      · refine ⟨2 * kb ^ 2 - kb, ?_⟩; ring
      · refine ⟨2 * kb ^ 2 + kb, ?_⟩; ring
    have hc2 : Even (c ^ 2 - c) := by
      rcases Int.even_or_odd c with ⟨kc, rfl⟩ | ⟨kc, rfl⟩
      · refine ⟨2 * kc ^ 2 - kc, ?_⟩; ring
      · refine ⟨2 * kc ^ 2 + kc, ?_⟩; ring
    rcases ha2 with ⟨ka, hka⟩
    rcases hb2 with ⟨kb, hkb⟩
    rcases hc2 with ⟨kc, hkc⟩
    refine ⟨ka + kb + kc + m, ?_⟩
    omega
  rcases hpar with ⟨q, hq⟩
  omega

private lemma even_sq_sub_self (a : ℤ) : Even (a ^ 2 - a) := by
  have h : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
  let k := a / 2
  change a = 2 * k ∨ a = 2 * k + 1 at h
  rcases h with h | h
  · exact ⟨2 * k ^ 2 - k, by rw [h]; ring⟩
  · exact ⟨2 * k ^ 2 + k, by rw [h]; ring⟩

private lemma odd_coordinate_sq_eq_one_or_ge_nine (a : ℤ) :
    (2 * a + 1) ^ 2 = 1 ∨ 9 ≤ (2 * a + 1) ^ 2 := by
  by_cases h : a = 0 ∨ a = -1
  · rcases h with h | h <;> subst a <;> norm_num
  · right
    by_cases ha : 0 ≤ a
    · have hle : (3 : ℤ) ≤ 2 * a + 1 := by omega
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 3) hle]
    · have hle : (3 : ℤ) ≤ -(2 * a + 1) := by omega
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 3) hle]

/-- Within a layer, distinct centers touch or have squared distance at least two. -/
theorem distSq_same_layer_eq_one_or_ge_two (ξ : ℤ → LayerType) (n : ℤ) {p q : FCCPoint} (hpq : p ≠ q) :
    distSq4 (sphereCenter ξ n p) (sphereCenter ξ n q) = 1 ∨
      2 ≤ distSq4 (sphereCenter ξ n p) (sphereCenter ξ n q) := by
  have hne : p.i - q.i ≠ 0 ∨ p.j - q.j ≠ 0 ∨ p.k - q.k ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    cases p; cases q
    simp only [FCCPoint.mk.injEq] at *
    omega
  have heven : Even ((p.i - q.i) + (p.j - q.j) + (p.k - q.k)) := by
    rcases p.even_sum with ⟨mp, hmp⟩
    rcases q.even_sum with ⟨mq, hmq⟩
    refine ⟨mp - mq, ?_⟩
    omega
  have hsq_int : (2 : ℤ) ≤ (p.i - q.i) ^ 2 + (p.j - q.j) ^ 2 + (p.k - q.k) ^ 2 :=
    even_sum_sq_ge_two heven hne
  have hsquares_even :
      Even ((p.i - q.i) ^ 2 + (p.j - q.j) ^ 2 + (p.k - q.k) ^ 2) := by
    obtain ⟨i, hi⟩ := even_sq_sub_self (p.i - q.i)
    obtain ⟨j, hj⟩ := even_sq_sub_self (p.j - q.j)
    obtain ⟨k, hk⟩ := even_sq_sub_self (p.k - q.k)
    obtain ⟨m, hm⟩ := heven
    exact ⟨i + j + k + m, by omega⟩
  have hgap : ((p.i - q.i) ^ 2 + (p.j - q.j) ^ 2 + (p.k - q.k) ^ 2 = 2) ∨
      (4 ≤ (p.i - q.i) ^ 2 + (p.j - q.j) ^ 2 + (p.k - q.k) ^ 2) := by
    obtain ⟨m, hm⟩ := hsquares_even
    omega
  unfold distSq4 sphereCenter fccEmbed
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hid :
      (((p.i : ℝ) / Real.sqrt 2 + (cumShift ξ n).1 - ((q.i : ℝ) / Real.sqrt 2 + (cumShift ξ n).1)) ^ 2 +
       ((p.j : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.1 - ((q.j : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.1)) ^ 2 +
       ((p.k : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.2 - ((q.k : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.2)) ^ 2 +
       (cumHeight ξ n - cumHeight ξ n) ^ 2)
      = (((p.i : ℝ) - q.i) ^ 2 + ((p.j : ℝ) - q.j) ^ 2 + ((p.k : ℝ) - q.k) ^ 2) / (Real.sqrt 2 ^ 2) := by
    field_simp [hne2]
    ring
  rw [hid, hs2]
  rcases hgap with h | h
  · left
    have hr : ((p.i : ℝ) - q.i) ^ 2 + ((p.j : ℝ) - q.j) ^ 2 +
        ((p.k : ℝ) - q.k) ^ 2 = 2 := by exact_mod_cast h
    linarith
  · right
    have hr : (4 : ℝ) ≤ ((p.i : ℝ) - q.i) ^ 2 + ((p.j : ℝ) - q.j) ^ 2 +
        ((p.k : ℝ) - q.k) ^ 2 := by exact_mod_cast h
    linarith

/-- Between adjacent layers, centers touch or have squared distance at least two. -/
theorem distSq_adj_layer_eq_one_or_ge_two (ξ : ℤ → LayerType) (n : ℤ) (p q : FCCPoint) :
    distSq4 (sphereCenter ξ n p) (sphereCenter ξ (n + 1) q) = 1 ∨
      2 ≤ distSq4 (sphereCenter ξ n p) (sphereCenter ξ (n + 1) q) := by
  have hs_succ := cumShift_succ ξ n
  have hz_succ := cumHeight_succ ξ n
  unfold distSq4 sphereCenter fccEmbed
  rw [hs_succ, hz_succ]
  unfold add3
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  cases htype : ξ n with
  | T =>
    simp only [layerShift]
    have hhT : (cumHeight ξ n - (cumHeight ξ n + layerHeight .T)) ^ 2 = 5 / 8 := by
      have : cumHeight ξ n - (cumHeight ξ n + layerHeight .T) = - layerHeight .T := by ring
      rw [this, neg_sq, layerHeight_sq_T]
    rw [hhT]
    have hodd_i : (1 : ℤ) ≤ (2 * (q.i - p.i) + 1) ^ 2 := odd_sq_ge_one (q.i - p.i)
    have hodd_j : (1 : ℤ) ≤ (2 * (q.j - p.j) + 1) ^ 2 := odd_sq_ge_one (q.j - p.j)
    have hodd_k : (1 : ℤ) ≤ (2 * (q.k - p.k) + 1) ^ 2 := odd_sq_ge_one (q.k - p.k)
    have hgap :
        (2 * (q.i - p.i) + 1) ^ 2 + (2 * (q.j - p.j) + 1) ^ 2 +
          (2 * (q.k - p.k) + 1) ^ 2 = 3 ∨
        11 ≤ (2 * (q.i - p.i) + 1) ^ 2 + (2 * (q.j - p.j) + 1) ^ 2 +
          (2 * (q.k - p.k) + 1) ^ 2 := by
      rcases odd_coordinate_sq_eq_one_or_ge_nine (q.i - p.i) with hi | hi <;>
        rcases odd_coordinate_sq_eq_one_or_ge_nine (q.j - p.j) with hj | hj <;>
        rcases odd_coordinate_sq_eq_one_or_ge_nine (q.k - p.k) with hk | hk <;> omega
    have hhor :
        ((p.i : ℝ) / Real.sqrt 2 + (cumShift ξ n).1 -
          ((q.i : ℝ) / Real.sqrt 2 + ((cumShift ξ n).1 + 1 / (2 * Real.sqrt 2)))) ^ 2 +
        ((p.j : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.1 -
          ((q.j : ℝ) / Real.sqrt 2 + ((cumShift ξ n).2.1 + 1 / (2 * Real.sqrt 2)))) ^ 2 +
        ((p.k : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.2 -
          ((q.k : ℝ) / Real.sqrt 2 + ((cumShift ξ n).2.2 + 1 / (2 * Real.sqrt 2)))) ^ 2
        = ((2 * ((q.i : ℝ) - p.i) + 1) ^ 2 +
           (2 * ((q.j : ℝ) - p.j) + 1) ^ 2 +
           (2 * ((q.k : ℝ) - p.k) + 1) ^ 2) / (4 * (Real.sqrt 2 ^ 2)) := by
      field_simp [hne2]
      ring
    rw [hhor, hs2]
    rcases hgap with h | h
    · left
      have hr : (2 * ((q.i : ℝ) - p.i) + 1) ^ 2 + (2 * ((q.j : ℝ) - p.j) + 1) ^ 2 +
          (2 * ((q.k : ℝ) - p.k) + 1) ^ 2 = 3 := by exact_mod_cast h
      linarith
    · right
      have hr : (11 : ℝ) ≤ (2 * ((q.i : ℝ) - p.i) + 1) ^ 2 +
          (2 * ((q.j : ℝ) - p.j) + 1) ^ 2 + (2 * ((q.k : ℝ) - p.k) + 1) ^ 2 := by
        exact_mod_cast h
      linarith
  | O =>
    simp only [layerShift]
    have hhO : (cumHeight ξ n - (cumHeight ξ n + layerHeight .O)) ^ 2 = 1 / 2 := by
      have : cumHeight ξ n - (cumHeight ξ n + layerHeight .O) = - layerHeight .O := by ring
      rw [this, neg_sq, layerHeight_sq_O]
    rw [hhO]
    -- Since q.i + q.j + q.k and p.i + p.j + p.k are both even, (q.i - p.i + 1) + (q.j - p.j) + (q.k - p.k) is odd, hence nonzero.
    have hnotall0 : (q.i - p.i + 1) ≠ 0 ∨ (q.j - p.j) ≠ 0 ∨ (q.k - p.k) ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases p.even_sum with ⟨mp, hmp⟩
      rcases q.even_sum with ⟨mq, hmq⟩
      omega
    have hpos_int : (1 : ℤ) ≤ (q.i - p.i + 1) ^ 2 + (q.j - p.j) ^ 2 + (q.k - p.k) ^ 2 := by
      have hgt : (0 : ℤ) < (q.i - p.i + 1) ^ 2 + (q.j - p.j) ^ 2 + (q.k - p.k) ^ 2 := by
        rcases hnotall0 with h1 | h2 | h3
        · have := sq_pos_of_ne_zero h1; positivity
        · have := sq_pos_of_ne_zero h2; positivity
        · have := sq_pos_of_ne_zero h3; positivity
      omega
    have hgap : (q.i - p.i + 1) ^ 2 + (q.j - p.j) ^ 2 + (q.k - p.k) ^ 2 = 1 ∨
        3 ≤ (q.i - p.i + 1) ^ 2 + (q.j - p.j) ^ 2 + (q.k - p.k) ^ 2 := by
      obtain ⟨i, hi⟩ := even_sq_sub_self (q.i - p.i + 1)
      obtain ⟨j, hj⟩ := even_sq_sub_self (q.j - p.j)
      obtain ⟨k, hk⟩ := even_sq_sub_self (q.k - p.k)
      obtain ⟨m, hm⟩ := p.even_sum
      obtain ⟨l, hl⟩ := q.even_sum
      omega
    have hhor :
        ((p.i : ℝ) / Real.sqrt 2 + (cumShift ξ n).1 -
          ((q.i : ℝ) / Real.sqrt 2 + ((cumShift ξ n).1 + 1 / Real.sqrt 2))) ^ 2 +
        ((p.j : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.1 -
          ((q.j : ℝ) / Real.sqrt 2 + ((cumShift ξ n).2.1 + 0))) ^ 2 +
        ((p.k : ℝ) / Real.sqrt 2 + (cumShift ξ n).2.2 -
          ((q.k : ℝ) / Real.sqrt 2 + ((cumShift ξ n).2.2 + 0))) ^ 2
        = (((q.i : ℝ) - p.i + 1) ^ 2 + ((q.j : ℝ) - p.j) ^ 2 + ((q.k : ℝ) - p.k) ^ 2) / (Real.sqrt 2 ^ 2) := by
      field_simp [hne2]
      ring
    rw [hhor, hs2]
    rcases hgap with h | h
    · left
      have hr : ((q.i : ℝ) - p.i + 1) ^ 2 + ((q.j : ℝ) - p.j) ^ 2 +
          ((q.k : ℝ) - p.k) ^ 2 = 1 := by exact_mod_cast h
      linarith
    · right
      have hr : (3 : ℝ) ≤ ((q.i : ℝ) - p.i + 1) ^ 2 + ((q.j : ℝ) - p.j) ^ 2 +
          ((q.k : ℝ) - p.k) ^ 2 := by exact_mod_cast h
      linarith

/-- Monotonicity and lower step bound of `cumHeight`: every step increases height by at least `√(1/2)`. -/
lemma cumHeight_add_nat_ge (ξ : ℤ → LayerType) (n : ℤ) (d : ℕ) :
    cumHeight ξ n + (d : ℝ) * Real.sqrt (1 / 2 : ℝ) ≤ cumHeight ξ (n + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : (n + ((k + 1 : ℕ) : ℤ)) = (n + (k : ℤ)) + 1 := by omega
    rw [hstep, cumHeight_succ]
    have hge := layerHeight_ge_inv_sqrt2 (ξ (n + k))
    push_cast
    linarith

/-- Symmetric property of `distSq4`. -/
lemma distSq4_comm (a b : Vec4) : distSq4 a b = distSq4 b a := by
  unfold distSq4
  ring

/-- Non-adjacent layers (`n + 2 ≤ m`) have vertical separation ≥ `2 * √(1/2) = √2`,
so squared 4D distance is ≥ 2 > 1. -/
theorem distSq_far_layer_ge_two (ξ : ℤ → LayerType) {n m : ℤ} (hnm : n + 2 ≤ m) (p q : FCCPoint) :
    2 ≤ distSq4 (sphereCenter ξ n p) (sphereCenter ξ m q) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = n + (d + 2 : ℕ) := ⟨(m - n - 2).toNat, by omega⟩
  have hdiff : 2 * Real.sqrt (1 / 2 : ℝ) ≤ cumHeight ξ m - cumHeight ξ n := by
    rw [hd]
    have hbound := cumHeight_add_nat_ge ξ n (d + 2)
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt (1 / 2 : ℝ) := by positivity
    have hcast : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hbound
    linarith
  have hsq_two : (2 * Real.sqrt (1 / 2 : ℝ)) ^ 2 = 2 := by
    have : (2 * Real.sqrt (1 / 2 : ℝ)) ^ 2 = 4 * (Real.sqrt (1 / 2 : ℝ) ^ 2) := by ring
    rw [this, Real.sq_sqrt (by norm_num)]
    norm_num
  have hvert_sq : 2 ≤ (cumHeight ξ n - cumHeight ξ m) ^ 2 := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (1 / 2 : ℝ) := by positivity
    have : (2 * Real.sqrt (1 / 2 : ℝ)) ^ 2 ≤ (cumHeight ξ m - cumHeight ξ n) ^ 2 :=
      pow_le_pow_left₀ hnonneg hdiff 2
    have hneg : (cumHeight ξ n - cumHeight ξ m) ^ 2 = (cumHeight ξ m - cumHeight ξ n) ^ 2 := by ring
    linarith
  unfold distSq4 sphereCenter
  nlinarith [sq_nonneg ((fccEmbed p).1 + (cumShift ξ n).1 - ((fccEmbed q).1 + (cumShift ξ m).1)),
             sq_nonneg ((fccEmbed p).2.1 + (cumShift ξ n).2.1 - ((fccEmbed q).2.1 + (cumShift ξ m).2.1)),
             sq_nonneg ((fccEmbed p).2.2 + (cumShift ξ n).2.2 - ((fccEmbed q).2.2 + (cumShift ξ m).2.2))]

/-- Any two distinct centers either touch or have distance at least √2.
The uniform gap makes noncontacts stable under sufficiently small deformations. -/
theorem pairwise_contact_or_gap (ξ : ℤ → LayerType)
    {n m : ℤ} {p q : FCCPoint} (hne : (n, p) ≠ (m, q)) :
    distSq4 (sphereCenter ξ n p) (sphereCenter ξ m q) = 1 ∨
      2 ≤ distSq4 (sphereCenter ξ n p) (sphereCenter ξ m q) := by
  by_cases hlayer : n = m
  · subst hlayer
    exact distSq_same_layer_eq_one_or_ge_two ξ n (fun h => hne (congrArg (Prod.mk n) h))
  · rcases lt_or_gt_of_ne hlayer with hlt | hgt
    · by_cases hadj : m = n + 1
      · subst hadj
        exact distSq_adj_layer_eq_one_or_ge_two ξ n p q
      · exact Or.inr (distSq_far_layer_ge_two ξ (by omega) p q)
    · rw [distSq4_comm]
      by_cases hadj : n = m + 1
      · subst hadj
        exact distSq_adj_layer_eq_one_or_ge_two ξ m q p
      · exact Or.inr (distSq_far_layer_ge_two ξ (by omega) q p)

/-- **Main Theorem 1 (Pairwise Non-Overlapping of Unit-Diameter Spheres in ℝ⁴)**:
For ANY bi-infinite stacking sequence `ξ : ℤ → LayerType`, any two distinct sphere indices
`(n, p) ≠ (m, q)` have squared Euclidean distance `≥ 1`. -/
theorem pairwise_non_overlapping (ξ : ℤ → LayerType)
    {n m : ℤ} {p q : FCCPoint} (hne : (n, p) ≠ (m, q)) :
    1 ≤ distSq4 (sphereCenter ξ n p) (sphereCenter ξ m q) := by
  rcases pairwise_contact_or_gap ξ hne with h | h <;> linarith

end FiniteAffineJamming
