-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.Geometry

/-!
# Strict Saturation of the 4D Layered FCC Packing (Covering Radius ≤ √(21/32) < 1)

This module proves strict saturation with a uniform margin:
for every bi-infinite sequence `ξ : ℤ → LayerType` and every point `y ∈ ℝ⁴`, there exists a sphere
center `sphereCenter ξ n p` within squared Euclidean distance `≤ 21 / 32 < 1`.

Consequently, no additional congruent unit-diameter sphere can be inserted anywhere in `ℝ⁴`
(whether under open-ball non-overlap `distSq ≥ 1` or tangent-free `distSq > 1`), and the packing
contains no cavity large enough to admit another unit-diameter sphere.
-/

noncomputable section

namespace FiniteAffineJamming

/-- Nearest integer rounding `roundNear u = ⌊u + 1/2⌋`. -/
def roundNear (u : ℝ) : ℤ := Int.floor (u + 1 / 2)

/-- Flipped integer changing parity by ±1 toward `u`. -/
def flipNear (u : ℝ) : ℤ :=
  if 0 ≤ u - (roundNear u : ℝ) then roundNear u + 1 else roundNear u - 1

lemma abs_sub_roundNear_le_half (u : ℝ) : |u - (roundNear u : ℝ)| ≤ 1 / 2 := by
  unfold roundNear
  have h1 : (Int.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h2 : u + 1 / 2 < (Int.floor (u + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

lemma sub_flipNear_sq (u : ℝ) :
    (u - (flipNear u : ℝ)) ^ 2 = (1 - |u - (roundNear u : ℝ)|) ^ 2 := by
  unfold flipNear
  split_ifs with hnonneg
  · rw [abs_of_nonneg hnonneg]
    push_cast
    ring
  · push Not at hnonneg
    rw [abs_of_neg hnonneg]
    push_cast
    ring

lemma flipNear_parity_change (u : ℝ) {a b : ℤ} (hodd : ¬ Even (roundNear u + a + b)) :
    Even (flipNear u + a + b) := by
  have hnot : Odd (roundNear u + a + b) := Int.not_even_iff_odd.mp hodd
  rcases hnot with ⟨k, hk⟩
  unfold flipNear
  split_ifs
  · refine ⟨k + 1, ?_⟩
    omega
  · refine ⟨k, ?_⟩
    omega

/-- Key algebraic lemma for `D₃` covering radius: if `0 ≤ b ≤ a ≤ 1/2` and `0 ≤ c ≤ a ≤ 1/2`,
then `(1 - a)^2 + b^2 + c^2 ≤ 1`. -/
lemma d3_flip_bound {a b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hba : b ≤ a) (hca : c ≤ a) (ha_half : a ≤ 1 / 2) :
    (1 - a) ^ 2 + b ^ 2 + c ^ 2 ≤ 1 := by
  have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
  have hc2 : c ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hca
  nlinarith

/-- **3D FCC (`D₃`) Covering Radius Theorem**:
Every point `x ∈ ℝ³` lies within squared Euclidean distance `≤ 1 / 2` of some `p : FCCPoint`. -/
theorem exists_fcc_distSq3_le_half (x : Vec3) :
    ∃ p : FCCPoint, distSq3 x (fccEmbed p) ≤ 1 / 2 := by
  let s2 := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sq_sqrt_two
  have hs2_ne : s2 ≠ 0 := sqrt_two_ne_zero
  let u1 := s2 * x.1
  let u2 := s2 * x.2.1
  let u3 := s2 * x.2.2
  let m1 := roundNear u1
  let m2 := roundNear u2
  let m3 := roundNear u3
  let a1 := |u1 - (m1 : ℝ)|
  let a2 := |u2 - (m2 : ℝ)|
  let a3 := |u3 - (m3 : ℝ)|
  have ha1_0 : 0 ≤ a1 := abs_nonneg _
  have ha2_0 : 0 ≤ a2 := abs_nonneg _
  have ha3_0 : 0 ≤ a3 := abs_nonneg _
  have ha1_h : a1 ≤ 1 / 2 := abs_sub_roundNear_le_half u1
  have ha2_h : a2 ≤ 1 / 2 := abs_sub_roundNear_le_half u2
  have ha3_h : a3 ≤ 1 / 2 := abs_sub_roundNear_le_half u3
  -- Suffices to find (i, j, k) with Even (i+j+k) and (u1-i)^2 + (u2-j)^2 + (u3-k)^2 ≤ 1
  suffices h_int : ∃ p : FCCPoint,
      (u1 - (p.i : ℝ)) ^ 2 + (u2 - (p.j : ℝ)) ^ 2 + (u3 - (p.k : ℝ)) ^ 2 ≤ 1 by
    rcases h_int with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    unfold distSq3 fccEmbed
    have hid :
        (x.1 - (p.i : ℝ) / s2) ^ 2 + (x.2.1 - (p.j : ℝ) / s2) ^ 2 + (x.2.2 - (p.k : ℝ) / s2) ^ 2
        = ((u1 - (p.i : ℝ)) ^ 2 + (u2 - (p.j : ℝ)) ^ 2 + (u3 - (p.k : ℝ)) ^ 2) / (s2 ^ 2) := by
      dsimp [u1, u2, u3]
      field_simp [hs2_ne]
    rw [hid, hs2_sq]
    linarith
  by_cases hev : Even (m1 + m2 + m3)
  · refine ⟨⟨m1, m2, m3, hev⟩, ?_⟩
    have h1 : (u1 - (m1 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ ha1_0 ha1_h 2
    have h2 : (u2 - (m2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ ha2_0 ha2_h 2
    have h3 : (u3 - (m3 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ ha3_0 ha3_h 2
    linarith
  · -- Flip whichever coordinate has the largest rounding error.
    by_cases hmax1 : a2 ≤ a1 ∧ a3 ≤ a1
    · have hev1 : Even (flipNear u1 + m2 + m3) := flipNear_parity_change u1 hev
      refine ⟨⟨flipNear u1, m2, m3, hev1⟩, ?_⟩
      rw [sub_flipNear_sq u1]
      have h2 : (u2 - (m2 : ℝ)) ^ 2 = a2 ^ 2 := (sq_abs _).symm
      have h3 : (u3 - (m3 : ℝ)) ^ 2 = a3 ^ 2 := (sq_abs _).symm
      rw [h2, h3]
      exact d3_flip_bound ha2_0 ha3_0 hmax1.1 hmax1.2 ha1_h
    · by_cases hmax2 : a1 ≤ a2 ∧ a3 ≤ a2
      · have hodd2 : ¬ Even (m2 + m1 + m3) := by
          intro h; apply hev; convert h using 1; ring
        have hev2' : Even (flipNear u2 + m1 + m3) := flipNear_parity_change u2 hodd2
        have hev2 : Even (m1 + flipNear u2 + m3) := by convert hev2' using 1; ring
        refine ⟨⟨m1, flipNear u2, m3, hev2⟩, ?_⟩
        rw [sub_flipNear_sq u2]
        have h1 : (u1 - (m1 : ℝ)) ^ 2 = a1 ^ 2 := (sq_abs _).symm
        have h3 : (u3 - (m3 : ℝ)) ^ 2 = a3 ^ 2 := (sq_abs _).symm
        rw [h1, h3]
        have hb := d3_flip_bound ha1_0 ha3_0 hmax2.1 hmax2.2 ha2_h
        linarith
      · have hmax3 : a1 ≤ a3 ∧ a2 ≤ a3 := by
          constructor
          · by_contra hc; push Not at hc
            by_cases h21 : a2 ≤ a1
            · exact hmax1 ⟨h21, le_of_lt hc⟩
            · push Not at h21
              exact hmax2 ⟨le_of_lt h21, le_of_lt (lt_trans hc h21)⟩
          · by_contra hc; push Not at hc
            by_cases h12 : a1 ≤ a2
            · exact hmax2 ⟨h12, le_of_lt hc⟩
            · push Not at h12
              exact hmax1 ⟨le_of_lt h12, le_of_lt (lt_trans hc h12)⟩
        have hodd3 : ¬ Even (m3 + m1 + m2) := by
          intro h; apply hev; convert h using 1; ring
        have hev3' : Even (flipNear u3 + m1 + m2) := flipNear_parity_change u3 hodd3
        have hev3 : Even (m1 + m2 + flipNear u3) := by convert hev3' using 1; ring
        refine ⟨⟨m1, m2, flipNear u3, hev3⟩, ?_⟩
        rw [sub_flipNear_sq u3]
        have h1 : (u1 - (m1 : ℝ)) ^ 2 = a1 ^ 2 := (sq_abs _).symm
        have h2 : (u2 - (m2 : ℝ)) ^ 2 = a2 ^ 2 := (sq_abs _).symm
        rw [h1, h2]
        have hb := d3_flip_bound ha1_0 ha2_0 hmax3.1 hmax3.2 ha3_h
        linarith

/-- Lower growth of `cumHeight` in the negative direction: `cumHeight ξ (-d) ≤ - d * √(1/2)`. -/
lemma cumHeight_neg_nat_le (ξ : ℤ → LayerType) (d : ℕ) :
    cumHeight ξ (-(d : ℤ)) ≤ - (d : ℝ) * Real.sqrt (1 / 2 : ℝ) := by
  have h := cumHeight_add_nat_ge ξ (-(d : ℤ)) d
  have hzero : (-(d : ℤ)) + (d : ℤ) = 0 := by omega
  rw [hzero] at h
  have hc0 : cumHeight ξ 0 = 0 := cumReal_zero _
  linarith

/-- Upper growth of `cumHeight` in the positive direction: `(d : ℝ) * √(1/2) ≤ cumHeight ξ d`. -/
lemma cumHeight_pos_nat_ge (ξ : ℤ → LayerType) (d : ℕ) :
    (d : ℝ) * Real.sqrt (1 / 2 : ℝ) ≤ cumHeight ξ (d : ℤ) := by
  have h := cumHeight_add_nat_ge ξ 0 d
  have hc0 : cumHeight ξ 0 = 0 := cumReal_zero _
  simpa [hc0] using h

/-- Strict monotonicity of `cumHeight ξ`. -/
lemma cumHeight_strictMono (ξ : ℤ → LayerType) : StrictMono (cumHeight ξ) := by
  refine strictMono_int_of_lt_succ (fun n => ?_)
  rw [cumHeight_succ]
  linarith [layerHeight_pos (ξ n)]

/-- Every real height `z ∈ ℝ` falls inside some layer interval `[cumHeight ξ n, cumHeight ξ (n + 1)]`. -/
lemma exists_bracketing_layer (ξ : ℤ → LayerType) (z : ℝ) :
    ∃ n : ℤ, cumHeight ξ n ≤ z ∧ z ≤ cumHeight ξ (n + 1) := by
  have hs_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  -- Find natural N large enough so cumHeight ξ (-N) ≤ z and z ≤ cumHeight ξ N
  obtain ⟨N1, hN1⟩ := exists_nat_gt (-z / Real.sqrt (1 / 2 : ℝ))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (z / Real.sqrt (1 / 2 : ℝ))
  let N := max N1 N2 + 1
  have hlow : cumHeight ξ (-(N : ℤ)) ≤ z := by
    have hleN : (-z / Real.sqrt (1 / 2 : ℝ)) < (N : ℝ) := by
      have : (N1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_trans (le_max_left N1 N2) (Nat.le_succ _))
      linarith
    have hmul : -z < (N : ℝ) * Real.sqrt (1 / 2 : ℝ) := (div_lt_iff₀ hs_pos).mp hleN
    have hcum := cumHeight_neg_nat_le ξ N
    linarith
  have hhigh : z ≤ cumHeight ξ (N : ℤ) := by
    have hleN : (z / Real.sqrt (1 / 2 : ℝ)) < (N : ℝ) := by
      have : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_trans (le_max_right N1 N2) (Nat.le_succ _))
      linarith
    have hmul : z < (N : ℝ) * Real.sqrt (1 / 2 : ℝ) := (div_lt_iff₀ hs_pos).mp hleN
    have hcum := cumHeight_pos_nat_ge ξ N
    linarith
  -- Induction across the finite interval of length `2 * N` starting at `-N`
  suffices h_walk : ∀ (k : ℕ) (a : ℤ), cumHeight ξ a ≤ z → z ≤ cumHeight ξ (a + k) →
      ∃ n : ℤ, cumHeight ξ n ≤ z ∧ z ≤ cumHeight ξ (n + 1) by
    have hspan : (-(N : ℤ)) + ((2 * N : ℕ) : ℤ) = (N : ℤ) := by omega
    apply h_walk (2 * N) (-(N : ℤ)) hlow
    rw [hspan]
    exact hhigh
  intro k
  induction k with
  | zero =>
    intro a hle hge
    simp at hge
    have heq : z = cumHeight ξ a := le_antisymm hge hle
    refine ⟨a, hle, ?_⟩
    rw [cumHeight_succ]
    linarith [layerHeight_pos (ξ a)]
  | succ m ih =>
    intro a hle hge
    by_cases hmid : z ≤ cumHeight ξ (a + (m : ℤ))
    · exact ih a hle hmid
    · push Not at hmid
      refine ⟨a + (m : ℤ), le_of_lt hmid, ?_⟩
      have hidx : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by omega
      rwa [hidx] at hge

/-- Nearest layer vertical squared distance bound: `∃ n, (z - cumHeight ξ n)^2 ≤ 5 / 32`. -/
theorem exists_layer_vert_sq_le (ξ : ℤ → LayerType) (z : ℝ) :
    ∃ n : ℤ, (z - cumHeight ξ n) ^ 2 ≤ 5 / 32 := by
  obtain ⟨n, hlo, hhi⟩ := exists_bracketing_layer ξ z
  have hstep := cumHeight_succ ξ n
  have hh_le := layerHeight_le_sqrt_five_eighths (ξ n)
  by_cases hhalf : z - cumHeight ξ n ≤ cumHeight ξ (n + 1) - z
  · refine ⟨n, ?_⟩
    have hdiff_nonneg : 0 ≤ z - cumHeight ξ n := by linarith
    have hdiff_le : z - cumHeight ξ n ≤ Real.sqrt (5 / 8 : ℝ) / 2 := by linarith
    have hsq : (z - cumHeight ξ n) ^ 2 ≤ (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    have hrhs : (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 = 5 / 32 := by
      have : (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 = (Real.sqrt (5 / 8 : ℝ) ^ 2) / 4 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  · push Not at hhalf
    refine ⟨n + 1, ?_⟩
    have hdiff_nonneg : 0 ≤ cumHeight ξ (n + 1) - z := by linarith
    have hdiff_le : cumHeight ξ (n + 1) - z ≤ Real.sqrt (5 / 8 : ℝ) / 2 := by linarith
    have hsq : (cumHeight ξ (n + 1) - z) ^ 2 ≤ (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    have hrhs : (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 = 5 / 32 := by
      have : (Real.sqrt (5 / 8 : ℝ) / 2) ^ 2 = (Real.sqrt (5 / 8 : ℝ) ^ 2) / 4 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsym : (z - cumHeight ξ (n + 1)) ^ 2 = (cumHeight ξ (n + 1) - z) ^ 2 := by ring
    linarith

/-- **Main Theorem 2 (Strict Saturation of the 4D Layered FCC Packing)**:
For ANY bi-infinite stacking sequence `ξ : ℤ → LayerType` and ANY point `y ∈ ℝ⁴`,
there exists a sphere center `(n, p)` with squared distance `≤ 21 / 32 < 1`. -/
theorem strictly_saturated (ξ : ℤ → LayerType) (y : Vec4) :
    ∃ (n : ℤ) (p : FCCPoint), distSq4 y (sphereCenter ξ n p) ≤ 21 / 32 := by
  obtain ⟨n, hn⟩ := exists_layer_vert_sq_le ξ y.2.2.2
  let y_hor_shifted : Vec3 :=
    (y.1 - (cumShift ξ n).1, y.2.1 - (cumShift ξ n).2.1, y.2.2.1 - (cumShift ξ n).2.2)
  obtain ⟨p, hp⟩ := exists_fcc_distSq3_le_half y_hor_shifted
  refine ⟨n, p, ?_⟩
  unfold distSq4 sphereCenter
  unfold distSq3 at hp
  dsimp [y_hor_shifted] at hp
  have hsplit :
      (y.1 - ((fccEmbed p).1 + (cumShift ξ n).1)) ^ 2 +
      (y.2.1 - ((fccEmbed p).2.1 + (cumShift ξ n).2.1)) ^ 2 +
      (y.2.2.1 - ((fccEmbed p).2.2 + (cumShift ξ n).2.2)) ^ 2
      = (y.1 - (cumShift ξ n).1 - (fccEmbed p).1) ^ 2 +
        (y.2.1 - (cumShift ξ n).2.1 - (fccEmbed p).2.1) ^ 2 +
        (y.2.2.1 - (cumShift ξ n).2.2 - (fccEmbed p).2.2) ^ 2 := by ring
  linarith

end FiniteAffineJamming
