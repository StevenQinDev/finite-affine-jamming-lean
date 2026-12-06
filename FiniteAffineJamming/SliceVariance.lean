-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.NonHyperuniformity

/-! Finite-window fluctuation bounds for the layered packing. -/

noncomputable section

namespace FiniteAffineJamming

/-- Clamping `x` to `[p, q]` (`p ≤ q`): `clampInterval p q x = min q (max p x)`. -/
def clampInterval (p q x : ℝ) : ℝ := min q (max p x)

lemma clampInterval_nonneg_diff {p q c d : ℝ} (_hpq : p ≤ q) (hcd : c ≤ d) :
    0 ≤ clampInterval p q d - clampInterval p q c := by
  unfold clampInterval
  have hmax : max p c ≤ max p d := max_le_max_left p hcd
  have hmin : min q (max p c) ≤ min q (max p d) := min_le_min_left q hmax
  exact sub_nonneg.mpr hmin

/-- If `clampInterval p q d - clampInterval p q c > 0` (with `p ≤ q` and `c ≤ d`), then
the intervals `[p, q]` and `[c, d]` overlap (`p < d ∧ c < q`), so `|p - c| ≤ (q - p) + (d - c)`. -/
lemma dist_le_of_clamp_pos {p q c d : ℝ} (hpq : p ≤ q) (hcd : c ≤ d)
    (hpos : 0 < clampInterval p q d - clampInterval p q c) :
    |p - c| ≤ (q - p) + (d - c) := by
  unfold clampInterval at hpos
  have hpd : p < d := by
    by_contra hle; push Not at hle
    have hcd_p : c ≤ p := le_trans hcd hle
    rw [max_eq_left hle, max_eq_left hcd_p] at hpos
    linarith
  have hcq : c < q := by
    by_contra hge; push Not at hge
    have hd_q : q ≤ d := le_trans hge hcd
    have hm1 : q ≤ max p c := le_trans hge (le_max_right p c)
    have hm2 : q ≤ max p d := le_trans hd_q (le_max_right p d)
    rw [min_eq_left hm1, min_eq_left hm2] at hpos
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Telescoping sum of `clampInterval p q (v (m + 1)) - clampInterval p q (v m)` over `m ∈ range M`. -/
lemma sum_clampInterval_telescope (p q : ℝ) (v : ℕ → ℝ) (M : ℕ) :
    (Finset.range M).sum (fun m => clampInterval p q (v (m + 1)) - clampInterval p q (v m))
    = clampInterval p q (v M) - clampInterval p q (v 0) :=
  Finset.sum_range_sub (fun m => clampInterval p q (v m)) M

lemma clampInterval_full {p q A B : ℝ} (hAp : A ≤ p) (hpq : p ≤ q) (hqB : q ≤ B) :
    clampInterval p q B - clampInterval p q A = q - p := by
  unfold clampInterval
  have h1 : max p B = B := max_eq_right (le_trans hpq hqB)
  have h2 : min q B = q := min_eq_left hqB
  have h3 : max p A = p := max_eq_left hAp
  have h4 : min q p = p := min_eq_right hpq
  rw [h1, h2, h3, h4]

/-- Monotonicity of `sampleZ ω` in step index `k`. -/
lemma sampleZ_mono {N : ℕ} (ω : Hypercube N) : Monotone (sampleZ ω) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  by_cases hk : k < N
  · rw [sampleZ_succ ω ⟨k, hk⟩]
    have hgap := (sampleGap_bounds ⟨k, hk⟩ ω).1
    linarith [layerHeight_pos .O]
  · unfold sampleZ
    have hsame : (Finset.univ : Finset (Fin N)).filter (fun j => j.val < k + 1) =
        (Finset.univ : Finset (Fin N)).filter (fun j => j.val < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := j.isLt
      omega
    rw [hsame]

/-- Lower bound on `sampleZ ω k`: for `k ≤ N`, `k * h_O ≤ sampleZ ω k`. -/
lemma sampleZ_ge_mul_hO {N : ℕ} (ω : Hypercube N) {k : ℕ} (hk : k ≤ N) :
    (k : ℝ) * layerHeight .O ≤ sampleZ ω k := by
  induction k with
  | zero => simp [sampleZ_zero]
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    have hm_le : m ≤ N := le_of_lt hm_lt
    rw [sampleZ_succ ω ⟨m, hm_lt⟩]
    have hgap := (sampleGap_bounds ⟨m, hm_lt⟩ ω).1
    have hprev := ih hm_le
    push_cast
    linarith

/-- Upper bound on `sampleZ ω k`: for `k ≤ N`, `sampleZ ω k ≤ k * h_T`. -/
lemma sampleZ_le_mul_hT {N : ℕ} (ω : Hypercube N) {k : ℕ} (hk : k ≤ N) :
    sampleZ ω k ≤ (k : ℝ) * layerHeight .T := by
  induction k with
  | zero => simp [sampleZ_zero]
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    have hm_le : m ≤ N := le_of_lt hm_lt
    rw [sampleZ_succ ω ⟨m, hm_lt⟩]
    have hgap := (sampleGap_bounds ⟨m, hm_lt⟩ ω).2
    have hprev := ih hm_le
    push_cast
    linarith

lemma ballSliceRaw_eq_zero_of_ge_two_mul {R z : ℝ} (hR : 0 ≤ R) (hz : 2 * R ≤ z) :
    ballSliceRaw R z = 0 := by
  unfold ballSliceRaw
  have hneg : R ^ 2 - (z - R) ^ 2 ≤ 0 := by nlinarith
  dsimp; rw [max_eq_left hneg]; simp

/-- Deterministic reference path `ω_ref := fun _ => false` (all-`O` spacing) and deterministic
reference integral surrogate `refIntegral N R`. -/
def refOmega (N : ℕ) : Hypercube N := fun _ => false

def refIntegral (N : ℕ) (R : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N)).sum (fun m =>
    sampleGap m (refOmega N) * ballSliceRaw R (sampleZ (refOmega N) m.val))

/-- **Zero-Calculus Common-Refinement Quadrature Bound**:
When `2 * R ≤ N * h_O`, for EVERY `ω ∈ Hypercube N`, the pathwise weighted gap sum
`∑ k, X_k(ω) * ballSliceRaw R (Z_k(ω))` differs from the deterministic constant `refIntegral N R`
by at most `6 * h_T * N * R²`. -/
theorem renewal_quadrature_bound {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hcover : 2 * R ≤ (N : ℝ) * layerHeight .O) (ω : Hypercube N) :
    |(Finset.univ : Finset (Fin N)).sum (fun k => sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) -
     refIntegral N R| ≤ 6 * layerHeight .T * (N : ℝ) * R ^ 2 := by
  -- Extend both partitions by one extra endpoint `Z* := max (sampleZ ω N) (sampleZ ω_ref N)` so they
  -- cover the EXACT same interval `[0, Z*]`, with `ballSliceRaw R = 0` at both right endpoints `≥ 2R`.
  let ω0 := refOmega N
  let Zstar := max (sampleZ ω N) (sampleZ ω0 N)
  let u : ℕ → ℝ := fun k => if k ≤ N then sampleZ ω k else Zstar
  let v : ℕ → ℝ := fun m => if m ≤ N then sampleZ ω0 m else Zstar
  have hu_le_eq : ∀ {j : ℕ}, j ≤ N → u j = sampleZ ω j := fun hj => by
    dsimp [u]; split_ifs; rfl
  have hv_le_eq : ∀ {j : ℕ}, j ≤ N → v j = sampleZ ω0 j := fun hj => by
    dsimp [v]; split_ifs; rfl
  have hu_gt_eq : ∀ {j : ℕ}, ¬ j ≤ N → u j = Zstar := fun hj => by
    dsimp [u]; split_ifs; rfl
  have hv_gt_eq : ∀ {j : ℕ}, ¬ j ≤ N → v j = Zstar := fun hj => by
    dsimp [v]; split_ifs; rfl
  have hu0 : u 0 = 0 := by rw [hu_le_eq (Nat.zero_le N), sampleZ_zero]
  have hv0 : v 0 = 0 := by rw [hv_le_eq (Nat.zero_le N), sampleZ_zero]
  have huEnd : u (N + 1) = Zstar := hu_gt_eq (by omega)
  have hvEnd : v (N + 1) = Zstar := hv_gt_eq (by omega)
  have hu_step : ∀ k < N + 1, u k ≤ u (k + 1) := by
    intro k hk
    by_cases hlt : k < N
    · have hk1 : k + 1 ≤ N := hlt
      have hk0 : k ≤ N := le_of_lt hlt
      rw [hu_le_eq hk0, hu_le_eq hk1]
      exact sampleZ_mono ω (Nat.le_succ k)
    · have heq : k = N := by omega
      rw [heq, hu_le_eq le_rfl, huEnd]
      exact le_max_left _ _
  have hv_step : ∀ m < N + 1, v m ≤ v (m + 1) := by
    intro m hm
    by_cases hlt : m < N
    · have hm1 : m + 1 ≤ N := hlt
      have hm0 : m ≤ N := le_of_lt hlt
      rw [hv_le_eq hm0, hv_le_eq hm1]
      exact sampleZ_mono ω0 (Nat.le_succ m)
    · have heq : m = N := by omega
      rw [heq, hv_le_eq le_rfl, hvEnd]
      exact le_max_right _ _
  have hu_bound : ∀ k ≤ N + 1, 0 ≤ u k ∧ u k ≤ Zstar := by
    intro k hk
    by_cases hle : k ≤ N
    · rw [hu_le_eq hle]
      refine ⟨?_, le_trans (sampleZ_mono ω hle) (le_max_left _ _)⟩
      have h0 := sampleZ_mono ω (Nat.zero_le k)
      simpa [sampleZ_zero] using h0
    · have heq : k = N + 1 := by omega
      rw [heq, huEnd]
      exact ⟨le_trans (by linarith [hR]) (le_trans hcover (le_trans (sampleZ_ge_mul_hO ω le_rfl) (le_max_left _ _))), le_rfl⟩
  have hv_bound : ∀ m ≤ N + 1, 0 ≤ v m ∧ v m ≤ Zstar := by
    intro m hm
    by_cases hle : m ≤ N
    · rw [hv_le_eq hle]
      refine ⟨?_, le_trans (sampleZ_mono ω0 hle) (le_max_right _ _)⟩
      have h0 := sampleZ_mono ω0 (Nat.zero_le m)
      simpa [sampleZ_zero] using h0
    · have heq : m = N + 1 := by omega
      rw [heq, hvEnd]
      exact ⟨le_trans (by linarith [hR]) (le_trans hcover (le_trans (sampleZ_ge_mul_hO ω0 le_rfl) (le_max_right _ _))), le_rfl⟩
  -- Notice that at `k = N`, `u N = sampleZ ω N ≥ N * h_O ≥ 2 * R`, so `ballSliceRaw R (u N) = 0`,
  -- and similarly `ballSliceRaw R (v N) = 0`.
  let g := ballSliceRaw R
  have h_uN_zero : g (u N) = 0 := by
    dsimp [g]
    rw [hu_le_eq le_rfl]
    exact ballSliceRaw_eq_zero_of_ge_two_mul hR (le_trans hcover (sampleZ_ge_mul_hO ω le_rfl))
  have h_vN_zero : g (v N) = 0 := by
    dsimp [g]
    rw [hv_le_eq le_rfl]
    exact ballSliceRaw_eq_zero_of_ge_two_mul hR (le_trans hcover (sampleZ_ge_mul_hO ω0 le_rfl))
  -- Express both sums over `range (N + 1)` using `(u (k+1) - u k) * g(u k)` and `(v (m+1) - v m) * g(v m)`.
  have hsum_u : (Finset.univ : Finset (Fin N)).sum (fun k => sampleGap k ω * g (sampleZ ω k.val))
      = (Finset.range (N + 1)).sum (fun k => (u (k + 1) - u k) * g (u k)) := by
    rw [Finset.sum_range_succ, h_uN_zero, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk0 : k.val ≤ N := le_of_lt k.isLt
    have hk1 : k.val + 1 ≤ N := k.isLt
    rw [hu_le_eq hk0, hu_le_eq hk1, sampleZ_succ]
    ring
  have hsum_v : refIntegral N R
      = (Finset.range (N + 1)).sum (fun m => (v (m + 1) - v m) * g (v m)) := by
    change (Finset.univ : Finset (Fin N)).sum (fun m => sampleGap m ω0 * g (sampleZ ω0 m.val)) = _
    rw [Finset.sum_range_succ, h_vN_zero, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hm0 : m.val ≤ N := le_of_lt m.isLt
    have hm1 : m.val + 1 ≤ N := m.isLt
    rw [hv_le_eq hm0, hv_le_eq hm1, sampleZ_succ]
    ring
  rw [hsum_u, hsum_v]
  -- Define symmetric double-refinement overlap `ov p q c d := max 0 (min q d - max p c)`.
  let ov (p q c d : ℝ) : ℝ := max 0 (min q d - max p c)
  have hov_eq_clamp : ∀ {p q c d : ℝ}, p ≤ q → c ≤ d →
      ov p q c d = clampInterval p q d - clampInterval p q c := by
    intro p q c d hpq hcd
    dsimp [ov, clampInterval]
    rcases le_total d p with hdp | hpd
    · have hcp : c ≤ p := le_trans hcd hdp
      have hmin_le : min q d ≤ max p c := le_trans (min_le_right q d) (le_trans hdp (le_max_left p c))
      have lhs0 : max 0 (min q d - max p c) = 0 := max_eq_left (sub_nonpos.mpr hmin_le)
      rw [lhs0, max_eq_left hdp, max_eq_left hcp, sub_self]
    · rcases le_total q c with hqc | hcq
      · have hqd : q ≤ d := le_trans hqc hcd
        have hmin_le : min q d ≤ max p c := le_trans (min_le_left q d) (le_trans hqc (le_max_right p c))
        have lhs0 : max 0 (min q d - max p c) = 0 := max_eq_left (sub_nonpos.mpr hmin_le)
        have hq_maxd : q ≤ max p d := le_trans hqd (le_max_right p d)
        have hq_maxc : q ≤ max p c := le_trans hqc (le_max_right p c)
        rw [lhs0, min_eq_left hq_maxd, min_eq_left hq_maxc, sub_self]
      · have hmin_ge : max p c ≤ min q d := le_min (max_le hpq hcq) (max_le hpd hcd)
        have lhs_eq : max 0 (min q d - max p c) = min q d - max p c := max_eq_right (sub_nonneg.mpr hmin_ge)
        rw [lhs_eq, max_eq_right hpd, min_eq_right (max_le hpq hcq)]
  have hov_symm : ∀ p q c d, ov p q c d = ov c d p q := by
    intro p q c d; dsimp [ov]; rw [min_comm q d, max_comm p c]
  have hrow_sum : ∀ k ∈ Finset.range (N + 1),
      (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1))) = u (k + 1) - u k := by
    intro k hk
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have huk := hu_step k hk_lt
    have hcongr : (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1))) =
        (Finset.range (N + 1)).sum (fun m => clampInterval (u k) (u (k + 1)) (v (m + 1)) - clampInterval (u k) (u (k + 1)) (v m)) :=
      Finset.sum_congr rfl (fun m hm => hov_eq_clamp huk (hv_step m (Finset.mem_range.mp hm)))
    rw [hcongr, sum_clampInterval_telescope, hvEnd, hv0]
    exact clampInterval_full (hu_bound k (le_of_lt hk_lt)).1 huk (hu_bound (k + 1) hk_lt).2
  have hcol_sum : ∀ m ∈ Finset.range (N + 1),
      (Finset.range (N + 1)).sum (fun k => ov (u k) (u (k + 1)) (v m) (v (m + 1))) = v (m + 1) - v m := by
    intro m hm
    have hm_lt : m < N + 1 := Finset.mem_range.mp hm
    have hvm := hv_step m hm_lt
    have hcongr : (Finset.range (N + 1)).sum (fun k => ov (u k) (u (k + 1)) (v m) (v (m + 1))) =
        (Finset.range (N + 1)).sum (fun k => clampInterval (v m) (v (m + 1)) (u (k + 1)) - clampInterval (v m) (v (m + 1)) (u k)) :=
      Finset.sum_congr rfl (fun k hk => by
        rw [hov_symm]
        exact hov_eq_clamp hvm (hu_step k (Finset.mem_range.mp hk)))
    rw [hcongr, sum_clampInterval_telescope, huEnd, hu0]
    exact clampInterval_full (hv_bound m (le_of_lt hm_lt)).1 hvm (hv_bound (m + 1) hm_lt).2
  -- Rewrite both sums as double sums over `(k, m) ∈ range (N+1) × range (N+1)`.
  have hdouble_u : (Finset.range (N + 1)).sum (fun k => (u (k + 1) - u k) * g (u k)) =
      (Finset.range (N + 1)).sum (fun k =>
        (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1)) * g (u k))) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [← Finset.sum_mul, hrow_sum k hk]
  have hdouble_v : (Finset.range (N + 1)).sum (fun m => (v (m + 1) - v m) * g (v m)) =
      (Finset.range (N + 1)).sum (fun k =>
        (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1)) * g (v m))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← Finset.sum_mul, hcol_sum m hm]
  rw [hdouble_u, hdouble_v, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  -- Bound each overlap using the slice Lipschitz estimate. At a terminal
  -- interval the weight vanishes, so compare the other weight at 2R.
  have hg_2R : g (2 * R) = 0 := ballSliceRaw_eq_zero_of_ge_two_mul hR le_rfl
  have hhT_pos : 0 < layerHeight .T := layerHeight_pos .T
  have h6R_nn : 0 ≤ 6 * layerHeight .T * R ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hhT_pos)) (sq_nonneg R)
  have hcell_bound : ∀ k ∈ Finset.range (N + 1), ∀ m ∈ Finset.range (N + 1),
      |ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (g (u k) - g (v m))| ≤
      ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (6 * layerHeight .T * R ^ 2) := by
    intro k hk m hm
    have hk_lt := Finset.mem_range.mp hk
    have hm_lt := Finset.mem_range.mp hm
    have hov_nn : 0 ≤ ov (u k) (u (k + 1)) (v m) (v (m + 1)) := le_max_left _ _
    rw [abs_mul, abs_of_nonneg hov_nn]
    by_cases hov_pos : 0 < ov (u k) (u (k + 1)) (v m) (v (m + 1))
    · refine mul_le_mul_of_nonneg_left ?_ hov_nn
      have hclamp_pos : 0 < clampInterval (u k) (u (k + 1)) (v (m + 1)) - clampInterval (u k) (u (k + 1)) (v m) := by
        rw [← hov_eq_clamp (hu_step k hk_lt) (hv_step m hm_lt)]; exact hov_pos
      by_cases hkN : k < N
      · by_cases hmN : m < N
        · -- Both `k < N` and `m < N`
          have hdist := dist_le_of_clamp_pos (hu_step k hk_lt) (hv_step m hm_lt) hclamp_pos
          have hdu : u (k + 1) - u k ≤ layerHeight .T := by
            have hk0 : k ≤ N := le_of_lt hkN
            have hk1 : k + 1 ≤ N := hkN
            rw [hu_le_eq hk1, hu_le_eq hk0, sampleZ_succ ω ⟨k, hkN⟩]
            linarith [(sampleGap_bounds ⟨k, hkN⟩ ω).2]
          have hdv : v (m + 1) - v m ≤ layerHeight .T := by
            have hm0 : m ≤ N := le_of_lt hmN
            have hm1 : m + 1 ≤ N := hmN
            rw [hv_le_eq hm1, hv_le_eq hm0, sampleZ_succ ω0 ⟨m, hmN⟩]
            linarith [(sampleGap_bounds ⟨m, hmN⟩ ω0).2]
          have hlip := ballSliceRaw_lipschitz hR (u k) (v m)
          have h2hT : |u k - v m| ≤ 2 * layerHeight .T := by linarith
          calc |g (u k) - g (v m)|
              ≤ 3 * R ^ 2 * |u k - v m| := hlip
            _ ≤ 3 * R ^ 2 * (2 * layerHeight .T) := mul_le_mul_of_nonneg_left h2hT (by positivity)
            _ = 6 * layerHeight .T * R ^ 2 := by ring
        · -- `k < N` and `m = N`: `v N ≥ 2R`, `g (v N) = 0`, and `v N < u (k + 1)`.
          have hm_eq : m = N := by omega
          rw [hm_eq, h_vN_zero, sub_zero, ← sub_zero (g (u k)), ← hg_2R]
          have hvN_ge : 2 * R ≤ v N := by
            rw [hv_le_eq le_rfl]
            exact le_trans hcover (sampleZ_ge_mul_hO ω0 le_rfl)
          have hv_lt_uk1 : v N < u (k + 1) := by
            rw [hm_eq] at hov_pos
            dsimp [ov] at hov_pos
            rcases lt_max_iff.mp hov_pos with hfalse | hpos'
            · linarith
            · have h1 : max (u k) (v N) < min (u (k + 1)) (v (N + 1)) := by linarith
              exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1 (min_le_left _ _))
          have hdu : u (k + 1) - u k ≤ layerHeight .T := by
            have hk0 : k ≤ N := le_of_lt hkN
            have hk1 : k + 1 ≤ N := hkN
            rw [hu_le_eq hk1, hu_le_eq hk0, sampleZ_succ ω ⟨k, hkN⟩]
            linarith [(sampleGap_bounds ⟨k, hkN⟩ ω).2]
          by_cases huk_ge : 2 * R ≤ u k
          · have hg_uk : g (u k) = 0 := ballSliceRaw_eq_zero_of_ge_two_mul hR huk_ge
            rw [hg_uk, hg_2R, sub_self, abs_zero]; exact h6R_nn
          · push Not at huk_ge
            have habs : |u k - 2 * R| ≤ layerHeight .T := by
              rw [abs_le]; constructor <;> linarith
            calc |g (u k) - g (2 * R)|
                ≤ 3 * R ^ 2 * |u k - 2 * R| := ballSliceRaw_lipschitz hR (u k) (2 * R)
              _ ≤ 3 * R ^ 2 * layerHeight .T := mul_le_mul_of_nonneg_left habs (by positivity)
              _ ≤ 6 * layerHeight .T * R ^ 2 := by nlinarith [hhT_pos, sq_nonneg R]
      · have hk_eq : k = N := by omega
        by_cases hmN : m < N
        · rw [hk_eq, h_uN_zero, zero_sub, abs_neg, ← sub_zero (g (v m)), ← hg_2R]
          have huN_ge : 2 * R ≤ u N := by
            rw [hu_le_eq le_rfl]
            exact le_trans hcover (sampleZ_ge_mul_hO ω le_rfl)
          have hu_lt_vm1 : u N < v (m + 1) := by
            rw [hk_eq] at hov_pos
            dsimp [ov] at hov_pos
            rcases lt_max_iff.mp hov_pos with hfalse | hpos'
            · linarith
            · have h1 : max (u N) (v m) < min (u (N + 1)) (v (m + 1)) := by linarith
              exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
          have hdv : v (m + 1) - v m ≤ layerHeight .T := by
            have hm0 : m ≤ N := le_of_lt hmN
            have hm1 : m + 1 ≤ N := hmN
            rw [hv_le_eq hm1, hv_le_eq hm0, sampleZ_succ ω0 ⟨m, hmN⟩]
            linarith [(sampleGap_bounds ⟨m, hmN⟩ ω0).2]
          by_cases hvm_ge : 2 * R ≤ v m
          · have hg_vm : g (v m) = 0 := ballSliceRaw_eq_zero_of_ge_two_mul hR hvm_ge
            rw [hg_vm, hg_2R, sub_self, abs_zero]; exact h6R_nn
          · push Not at hvm_ge
            have habs : |v m - 2 * R| ≤ layerHeight .T := by
              rw [abs_le]; constructor <;> linarith
            calc |g (v m) - g (2 * R)|
                ≤ 3 * R ^ 2 * |v m - 2 * R| := ballSliceRaw_lipschitz hR (v m) (2 * R)
              _ ≤ 3 * R ^ 2 * layerHeight .T := mul_le_mul_of_nonneg_left habs (by positivity)
              _ ≤ 6 * layerHeight .T * R ^ 2 := by nlinarith [hhT_pos, sq_nonneg R]
        · have hm_eq : m = N := by omega
          rw [hk_eq, hm_eq, h_uN_zero, h_vN_zero, sub_self, abs_zero]
          exact h6R_nn
    · have hov_zero : ov (u k) (u (k + 1)) (v m) (v (m + 1)) = 0 :=
        le_antisymm (not_lt.mp hov_pos) hov_nn
      rw [hov_zero, zero_mul, zero_mul]
  have hZstar_eq : Zstar = sampleZ ω N := by
    dsimp [Zstar]
    refine max_eq_left ?_
    have hω0_eq : sampleZ ω0 N = (N : ℝ) * layerHeight .O := by
      unfold sampleZ
      have hall : (Finset.univ : Finset (Fin N)).filter (fun j => j.val < N) = Finset.univ := by
        ext j; simp
      rw [hall]
      have hval : ∀ j : Fin N, sampleGap j ω0 = layerHeight .O := by
        intro j
        unfold sampleGap ω0 refOmega rademacher meanGap halfDiffGap
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hω0_eq]
    exact sampleZ_ge_mul_hO ω le_rfl
  have hu_le_N : u (N + 1) - u 0 ≤ (N : ℝ) := by
    rw [huEnd, hu0, sub_zero, hZstar_eq]
    have hhT_le1 : layerHeight .T ≤ 1 := layerHeight_le_one .T
    calc sampleZ ω N ≤ (N : ℝ) * layerHeight .T := sampleZ_le_mul_hT ω le_rfl
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hhT_le1 (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  calc |(Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (g (u k) - g (v m))))|
      ≤ (Finset.range (N + 1)).sum (fun k =>
          |(Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (g (u k) - g (v m)))|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun m => |ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (g (u k) - g (v m))|)) :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun m => ov (u k) (u (k + 1)) (v m) (v (m + 1)) * (6 * layerHeight .T * R ^ 2))) :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun m hm => hcell_bound k hk m hm))
    _ = (Finset.range (N + 1)).sum (fun k => (u (k + 1) - u k) * (6 * layerHeight .T * R ^ 2)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [← Finset.sum_mul, hrow_sum k hk]
    _ = (u (N + 1) - u 0) * (6 * layerHeight .T * R ^ 2) := by
        rw [← Finset.sum_mul, Finset.sum_range_sub (fun k => u k) (N + 1)]
    _ ≤ (N : ℝ) * (6 * layerHeight .T * R ^ 2) :=
        mul_le_mul_of_nonneg_right hu_le_N h6R_nn
    _ = 6 * layerHeight .T * (N : ℝ) * R ^ 2 := by ring

/-- For a sample covering the observation window, the sum of squared slice
weights grows at least as fast as a positive constant times the seventh power of the radius. -/
theorem sum_ballSliceRaw_sq_ge_R7 {N : ℕ} {R : ℝ} (hR : 4 ≤ R)
    (hcover : 2 * R ≤ (N : ℝ) * layerHeight .O) (ω : Hypercube N) :
    (27 / 256 : ℝ) * R ^ 7 ≤
      (Finset.univ : Finset (Fin N)).sum (fun k => (ballSliceRaw R (sampleZ ω k.val)) ^ 2) := by
  -- Telescope the lengths of the sample intervals clipped to the central half-window.
  let p := 3 * R / 4
  let q := 5 * R / 4
  have hpq : p ≤ q := by dsimp [p, q]; linarith
  have hhT_lt1 : layerHeight .T ≤ 1 := layerHeight_le_one .T
  let cl (k : ℕ) : ℝ := clampInterval p q (sampleZ ω k)
  have htel : (Finset.range N).sum (fun k => cl (k + 1) - cl k) = R / 2 := by
    dsimp [cl]
    rw [sum_clampInterval_telescope]
    have hz0 : sampleZ ω 0 ≤ p := by rw [sampleZ_zero]; dsimp [p]; linarith
    have hzN : q ≤ sampleZ ω N := by
      have hq2 : q ≤ 2 * R := by dsimp [q]; linarith
      exact le_trans hq2 (le_trans hcover (sampleZ_ge_mul_hO ω le_rfl))
    rw [clampInterval_full hz0 hpq hzN]
    dsimp [p, q]; ring
  -- Lower-bound `(ballSliceRaw R (sampleZ ω k))²` by `(cl (k+1) - cl k) * ((27/64) * R^6)`.
  have hterm : ∀ k : Fin N,
      (cl (k.val + 1) - cl k.val) * ((27 / 64 : ℝ) * R ^ 6) ≤ (ballSliceRaw R (sampleZ ω k.val)) ^ 2 := by
    intro k
    have hdiff_nn : 0 ≤ cl (k.val + 1) - cl k.val :=
      clampInterval_nonneg_diff hpq (sampleZ_mono ω (Nat.le_succ k.val))
    by_cases hpos : 0 < cl (k.val + 1) - cl k.val
    · -- Overlap implies `p < sampleZ ω (k+1)` and `sampleZ ω k < q`.
      have hp_lt : p < sampleZ ω (k.val + 1) := by
        dsimp [cl, clampInterval] at hpos
        by_contra hle; push Not at hle
        have hk_le : sampleZ ω k.val ≤ p := le_trans (sampleZ_mono ω (Nat.le_succ k.val)) hle
        rw [max_eq_left hle, max_eq_left hk_le] at hpos; linarith
      have h_lt_q : sampleZ ω k.val < q := by
        dsimp [cl, clampInterval] at hpos
        by_contra hge; push Not at hge
        have hk1_ge : q ≤ sampleZ ω (k.val + 1) := le_trans hge (sampleZ_mono ω (Nat.le_succ k.val))
        have m1 : q ≤ max p (sampleZ ω k.val) := le_trans hge (le_max_right _ _)
        have m2 : q ≤ max p (sampleZ ω (k.val + 1)) := le_trans hk1_ge (le_max_right _ _)
        rw [min_eq_left m1, min_eq_left m2] at hpos; linarith
      have hstep_le1 : sampleZ ω (k.val + 1) - sampleZ ω k.val ≤ 1 := by
        rw [sampleZ_succ ω k]
        linarith [(sampleGap_bounds k ω).2, hhT_lt1]
      have hlo : R / 2 ≤ sampleZ ω k.val := by dsimp [p] at hp_lt; linarith
      have hhi : sampleZ ω k.val ≤ 3 * R / 2 := by dsimp [q] at h_lt_q; linarith
      have hcore := ballSliceRaw_sq_ge_on_core (by linarith : 0 ≤ R) hlo hhi
      -- Also `cl (k+1) - cl k ≤ sampleZ ω (k+1) - sampleZ ω k ≤ 1`.
      have hcl_le1 : cl (k.val + 1) - cl k.val ≤ 1 := by
        dsimp [cl, clampInterval]
        have hm1 : sampleZ ω k.val ≤ sampleZ ω (k.val + 1) := sampleZ_mono ω (Nat.le_succ k.val)
        let m_lo := max p (sampleZ ω k.val)
        let m_hi := max p (sampleZ ω (k.val + 1))
        have hm_diff : m_hi - m_lo ≤ 1 := by
          dsimp [m_lo, m_hi]
          rcases le_total p (sampleZ ω k.val) with g1 | g1 <;> rcases le_total p (sampleZ ω (k.val + 1)) with g2 | g2
          · rw [max_eq_right g1, max_eq_right g2]; linarith
          · rw [max_eq_right g1, max_eq_left g2]; linarith
          · rw [max_eq_left g1, max_eq_right g2]; linarith
          · rw [max_eq_left g1, max_eq_left g2]; linarith
        change min q m_hi - min q m_lo ≤ 1
        rcases le_total q m_lo with f1 | f1 <;> rcases le_total q m_hi with f2 | f2
        · rw [min_eq_left f1, min_eq_left f2]; linarith
        · rw [min_eq_left f1, min_eq_right f2]; linarith
        · rw [min_eq_right f1, min_eq_left f2]; linarith
        · rw [min_eq_right f1, min_eq_right f2]; linarith
      calc (cl (k.val + 1) - cl k.val) * ((27 / 64 : ℝ) * R ^ 6)
          ≤ 1 * ((27 / 64 : ℝ) * R ^ 6) := mul_le_mul_of_nonneg_right hcl_le1 (by positivity)
        _ = (27 / 64 : ℝ) * R ^ 6 := one_mul _
        _ ≤ (ballSliceRaw R (sampleZ ω k.val)) ^ 2 := hcore
    · have hz : cl (k.val + 1) - cl k.val = 0 := le_antisymm (not_lt.mp hpos) hdiff_nn
      rw [hz, zero_mul]
      exact sq_nonneg _
  have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun k _ => hterm k)
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => cl (k + 1) - cl k) N, htel] at hsum_ge
  nlinarith [pow_nonneg (by linarith : 0 ≤ R) 6]

/-- Standard horizon choice `horizonN R := ⌊2 * R / h_O⌋₊ + 2`, guaranteeing `2 * R ≤ horizonN R * h_O`
and `horizonN R ≤ 4 * R + 2` for `R ≥ 0`. -/
def horizonN (R : ℝ) : ℕ := Nat.floor (2 * R / layerHeight .O) + 2

lemma horizonN_covers {R : ℝ} (hR : 0 ≤ R) :
    2 * R ≤ (horizonN R : ℝ) * layerHeight .O ∧ (horizonN R : ℝ) ≤ 4 * R + 2 := by
  have hhO_pos : 0 < layerHeight .O := layerHeight_pos .O
  have hhO_ge_half : (1 / 2 : ℝ) ≤ layerHeight .O := by
    unfold layerHeight
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      norm_num
    rw [this]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold horizonN
  push_cast
  have hlt := Nat.lt_floor_add_one (2 * R / layerHeight .O)
  have hfl_le : (Nat.floor (2 * R / layerHeight .O) : ℝ) ≤ 2 * R / layerHeight .O :=
    Nat.floor_le (by positivity)
  have hcov : 2 * R ≤ ((Nat.floor (2 * R / layerHeight .O) : ℝ) + 2) * layerHeight .O := by
    have hmul : 2 * R < ((Nat.floor (2 * R / layerHeight .O) : ℝ) + 1) * layerHeight .O :=
      (div_lt_iff₀ hhO_pos).mp hlt
    nlinarith
  have hupper : 2 * R / layerHeight .O ≤ 4 * R := by
    rw [div_le_iff₀ hhO_pos]
    nlinarith
  exact ⟨hcov, by linarith⟩

/-- **Super-volumetric slice variance bound (`super_volumetric_variance_R7`)**:
There exist explicit positive constants `c_* > 0` and `R_0 ≥ 4` such that for all window radii
`R ≥ R_0` (with horizon `N = horizonN R`), the 4D spherical-window layer-averaged sphere count
`windowLayerSum N R` satisfies
`bernoulliVar N (windowLayerSum N R) ≥ c_* * R^7`,
which exceeds the 4D volume scale `R^4` on the anchored slice-sum model. -/
theorem super_volumetric_variance_R7 :
    ∃ (c_star R0 : ℝ), 0 < c_star ∧ 4 ≤ R0 ∧
      ∀ R : ℝ, R0 ≤ R →
        c_star * R ^ 7 ≤ bernoulliVar (horizonN R) (windowLayerSum (horizonN R) R) := by
  -- Express `windowLayerSum N R ω`:
  -- Since `sampleGap k ω = meanGap + halfDiffGap * rademacher k ω`, we have the exact algebraic identity:
  -- `meanGap * ∑ g_k + halfDiffGap * ∑ ε_k g_k = ∑ X_k g_k = refIntegral N R + rem(ω)`.
  -- Therefore:
  -- `∑ g_k - refIntegral N R / meanGap = - (halfDiffGap / meanGap) * ∑ ε_k g_k + rem(ω) / meanGap`.
  let ratio := halfDiffGap / meanGap
  have hmu_pos : 0 < meanGap := meanGap_pos
  have hmu_ne : meanGap ≠ 0 := ne_of_gt hmu_pos
  have hratio_pos : 0 < ratio := div_pos halfDiffGap_pos hmu_pos
  have hsc_pos : 0 < sectionConst := sectionConst_pos
  -- Main term variance coeff before multiplying by `sectionConst²`:
  -- `(1/2) * ratio² * (27 / 256) * R⁷` vs perturbation `(30 * h_T / meanGap)² * R⁶` (since for `R ≥ 4`, `4R + 2 ≤ 5R`, `6 * 5 = 30`).
  let c_raw := (1 / 4 : ℝ) * ratio ^ 2 * (27 / 256 : ℝ)
  have hc_raw_pos : 0 < c_raw := by dsimp [c_raw]; positivity
  let K_err := (30 * layerHeight .T / meanGap) ^ 2
  let R0 := max 4 (K_err / c_raw + 1)
  refine ⟨sectionConst ^ 2 * c_raw, R0, by positivity, le_max_left _ _, ?_⟩
  intro R hR
  have hR4 : 4 ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 ≤ R := by linarith
  let N := horizonN R
  obtain ⟨hcov, hN_le⟩ := horizonN_covers hR0
  have hN_5R : (N : ℝ) ≤ 5 * R := by dsimp [N]; linarith
  -- Decompose `S_raw ω := ∑ k, ballSliceRaw R (sampleZ ω k)`
  let S_raw (ω : Hypercube N) : ℝ :=
    (Finset.univ : Finset (Fin N)).sum (fun k => ballSliceRaw R (sampleZ ω k.val))
  let M_mart (ω : Hypercube N) : ℝ :=
    - ratio * (Finset.univ : Finset (Fin N)).sum (fun k =>
      rademacher k ω * ballSliceRaw R (sampleZ ω k.val))
  let E_rem (ω : Hypercube N) : ℝ :=
    ((Finset.univ : Finset (Fin N)).sum (fun k =>
      sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) - refIntegral N R) / meanGap
  let C_const : ℝ := refIntegral N R / meanGap
  have hdecomp : ∀ ω : Hypercube N, S_raw ω = (M_mart ω + E_rem ω) + C_const := by
    intro ω
    dsimp [S_raw, M_mart, E_rem, C_const, ratio]
    have hgap_expand :
        (Finset.univ : Finset (Fin N)).sum (fun k => sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) =
        meanGap * (Finset.univ : Finset (Fin N)).sum (fun k => ballSliceRaw R (sampleZ ω k.val)) +
        halfDiffGap * (Finset.univ : Finset (Fin N)).sum (fun k =>
          rademacher k ω * ballSliceRaw R (sampleZ ω k.val)) := by
      unfold sampleGap
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hgap_expand]
    field_simp [hmu_ne]
    ring
  -- Adding a constant `C_const` does not change `bernoulliVar`, and scaling by `sectionConst` scales variance by `sectionConst²`.
  have hW_eq : windowLayerSum N R = fun ω => sectionConst * ((M_mart ω + E_rem ω) + C_const) := by
    funext ω
    unfold windowLayerSum
    exact congrArg (sectionConst * ·) (hdecomp ω)
  have hvar_scale : bernoulliVar N (windowLayerSum N R) =
      sectionConst ^ 2 * bernoulliVar N (fun ω => M_mart ω + E_rem ω) := by
    rw [hW_eq]
    unfold bernoulliVar
    dsimp
    have hm : bernoulliMean N (fun ω => sectionConst * (M_mart ω + E_rem ω + C_const)) =
        sectionConst * (bernoulliMean N (fun ω => M_mart ω + E_rem ω) + C_const) := by
      rw [bernoulliMean_mul_const, bernoulliMean_add, bernoulliMean_const]
    rw [hm]
    have hpt : ∀ ω : Hypercube N,
        (sectionConst * (M_mart ω + E_rem ω + C_const) -
         sectionConst * (bernoulliMean N (fun ω => M_mart ω + E_rem ω) + C_const)) ^ 2 =
        sectionConst ^ 2 * ((M_mart ω + E_rem ω) - bernoulliMean N (fun ω => M_mart ω + E_rem ω)) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt]
    rw [bernoulliMean_mul_const]
  rw [hvar_scale, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg sectionConst)
  -- Apply `var_add_perturbation_ge N M_mart E_rem`.
  have hpert := var_add_perturbation_ge N M_mart E_rem
  -- Compute `bernoulliVar N M_mart` via `predictable_rademacher_var`.
  have hpred_all : ∀ k : Fin N, IsPredictableAt k (fun ω => ballSliceRaw R (sampleZ ω k.val)) :=
    fun k => sampleZ_predictable k (ballSliceRaw R)
  obtain ⟨hmean_rad, hvar_rad⟩ := predictable_rademacher_var N
    (fun k ω => ballSliceRaw R (sampleZ ω k.val)) hpred_all
  have hvar_M : bernoulliVar N M_mart =
      ratio ^ 2 * (Finset.univ : Finset (Fin N)).sum (fun k =>
        bernoulliMean N (fun ω => (ballSliceRaw R (sampleZ ω k.val)) ^ 2)) := by
    unfold bernoulliVar M_mart
    dsimp
    have hm0 : bernoulliMean N (fun ω => -ratio * (Finset.univ : Finset (Fin N)).sum
        (fun k => rademacher k ω * ballSliceRaw R (sampleZ ω k.val))) = 0 := by
      rw [bernoulliMean_mul_const, hmean_rad, mul_zero]
    rw [hm0]
    have hsq : ∀ ω, (-ratio * (Finset.univ : Finset (Fin N)).sum
        (fun k => rademacher k ω * ballSliceRaw R (sampleZ ω k.val)) - 0) ^ 2 =
        ratio ^ 2 * ((Finset.univ : Finset (Fin N)).sum
          (fun k => rademacher k ω * ballSliceRaw R (sampleZ ω k.val)) -
          bernoulliMean N (fun ω => (Finset.univ : Finset (Fin N)).sum
            (fun k => rademacher k ω * ballSliceRaw R (sampleZ ω k.val)))) ^ 2 := by
      intro ω; rw [hmean_rad]; ring
    simp_rw [hsq]
    rw [bernoulliMean_mul_const]
    exact congrArg (ratio ^ 2 * ·) hvar_rad
  -- Lower-bound the sum of expectations by `(27 / 256) * R⁷`:
  have hcore_mean : (27 / 256 : ℝ) * R ^ 7 ≤
      (Finset.univ : Finset (Fin N)).sum (fun k =>
        bernoulliMean N (fun ω => (ballSliceRaw R (sampleZ ω k.val)) ^ 2)) := by
    have hswap : (Finset.univ : Finset (Fin N)).sum (fun k =>
        bernoulliMean N (fun ω => (ballSliceRaw R (sampleZ ω k.val)) ^ 2)) =
        bernoulliMean N (fun ω => (Finset.univ : Finset (Fin N)).sum
          (fun k => (ballSliceRaw R (sampleZ ω k.val)) ^ 2)) := by
      unfold bernoulliMean
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [hswap]
    have hpt := sum_ballSliceRaw_sq_ge_R7 hR4 hcov
    calc (27 / 256 : ℝ) * R ^ 7
        = bernoulliMean N (fun _ => (27 / 256 : ℝ) * R ^ 7) := (bernoulliMean_const N _).symm
      _ ≤ _ := bernoulliMean_mono N hpt
  -- Upper-bound `bernoulliMean N (fun ω => E_rem ω ^ 2)` by `K_err * R⁶`.
  have herr_le : bernoulliMean N (fun ω => E_rem ω ^ 2) ≤ K_err * R ^ 6 := by
    have hpt_err : ∀ ω : Hypercube N, E_rem ω ^ 2 ≤ K_err * R ^ 6 := by
      intro ω
      dsimp [E_rem, K_err]
      have hq := renewal_quadrature_bound hR0 hcov ω
      have hq_5R : |(Finset.univ : Finset (Fin N)).sum (fun k =>
          sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) - refIntegral N R| ≤
          30 * layerHeight .T * R ^ 3 := by
        calc |(Finset.univ : Finset (Fin N)).sum (fun k =>
              sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) - refIntegral N R|
            ≤ 6 * layerHeight .T * (N : ℝ) * R ^ 2 := hq
          _ ≤ 6 * layerHeight .T * (5 * R) * R ^ 2 := by
              have h6_nn : 0 ≤ 6 * layerHeight .T * R ^ 2 :=
                mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (layerHeight_pos .T))) (sq_nonneg R)
              nlinarith
          _ = 30 * layerHeight .T * R ^ 3 := by ring
      have hdiv_abs : |E_rem ω| ≤ (30 * layerHeight .T / meanGap) * R ^ 3 := by
        dsimp [E_rem]
        rw [abs_div, abs_of_pos hmu_pos]
        calc |(Finset.univ : Finset (Fin N)).sum (fun k =>
              sampleGap k ω * ballSliceRaw R (sampleZ ω k.val)) - refIntegral N R| / meanGap
            ≤ (30 * layerHeight .T * R ^ 3) / meanGap := div_le_div_of_nonneg_right hq_5R (le_of_lt hmu_pos)
          _ = (30 * layerHeight .T / meanGap) * R ^ 3 := by ring
      have hsq_le : |E_rem ω| ^ 2 ≤ ((30 * layerHeight .T / meanGap) * R ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdiv_abs 2
      rw [sq_abs] at hsq_le
      calc E_rem ω ^ 2 ≤ ((30 * layerHeight .T / meanGap) * R ^ 3) ^ 2 := hsq_le
        _ = (30 * layerHeight .T / meanGap) ^ 2 * R ^ 6 := by ring
    calc bernoulliMean N (fun ω => E_rem ω ^ 2)
        ≤ bernoulliMean N (fun _ => K_err * R ^ 6) := bernoulliMean_mono N hpt_err
      _ = K_err * R ^ 6 := bernoulliMean_const N _
  -- Combine `hpert`, `hhalf_M_ge`, and `herr_le`:
  have hhalf_M_ge : 2 * c_raw * R ^ 7 ≤ (1 / 2 : ℝ) * bernoulliVar N M_mart := by
    rw [hvar_M]
    calc 2 * c_raw * R ^ 7
        = (1 / 2 : ℝ) * (ratio ^ 2 * ((27 / 256 : ℝ) * R ^ 7)) := by dsimp [c_raw]; ring
      _ ≤ (1 / 2 : ℝ) * (ratio ^ 2 * (Finset.univ : Finset (Fin N)).sum
            (fun k => bernoulliMean N (fun ω => (ballSliceRaw R (sampleZ ω k.val)) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore_mean (sq_nonneg ratio)) (by norm_num)
  have hR_large : K_err ≤ c_raw * R := by
    have hge : K_err / c_raw + 1 ≤ R := le_trans (le_max_right _ _) hR
    have h1 : K_err / c_raw < R := by linarith
    have h2 : K_err < R * c_raw := (div_lt_iff₀ hc_raw_pos).mp h1
    rw [mul_comm] at h2
    exact le_of_lt h2
  have hR6_pos : 0 ≤ R ^ 6 := pow_nonneg hR0 6
  have hdom : K_err * R ^ 6 ≤ c_raw * R ^ 7 := by
    calc K_err * R ^ 6 ≤ (c_raw * R) * R ^ 6 := mul_le_mul_of_nonneg_right hR_large hR6_pos
      _ = c_raw * R ^ 7 := by ring
  linarith


end FiniteAffineJamming
