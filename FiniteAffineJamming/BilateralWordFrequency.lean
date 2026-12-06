import FiniteAffineJamming.NonHyperuniformity
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Word frequencies of a bilateral fair sequence

A deterministic injection selecting pairwise disjoint words from a fair bilateral bit
sequence yields an independent sequence of uniformly distributed words.
-/

open scoped ENNReal ProbabilityTheory Topology
open MeasureTheory Filter Finset ProbabilityTheory

noncomputable section

namespace FiniteAffineJamming

private def fairBitMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure fairBitMeasure := by
  unfold fairBitMeasure
  infer_instance

private theorem fairBitMeasure_real_singleton (b : Bool) :
    fairBitMeasure.real {b} = 1 / 2 := by
  cases b <;> norm_num [fairBitMeasure]

private def fairBilateral : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ ↦ fairBitMeasure)

private instance : IsProbabilityMeasure fairBilateral := by
  unfold fairBilateral
  infer_instance

private def fairWord (m : ℕ) : Measure (Hypercube m) :=
  Measure.infinitePi (fun _ : Fin m ↦ fairBitMeasure)

private instance (m : ℕ) : IsProbabilityMeasure (fairWord m) := by
  unfold fairWord
  infer_instance

private theorem fairWord_real_singleton {m : ℕ} (w : Hypercube m) :
    (fairWord m).real {w} = 1 / (2 : ℝ) ^ m := by
  have hset : ({w} : Set (Hypercube m)) =
      Set.pi (↑(univ : Finset (Fin m))) (fun j ↦ {w j}) := by
    ext u
    simp only [Set.mem_singleton_iff, coe_univ, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h _ ↦ congrFun h _, fun h ↦ funext h⟩
  unfold fairWord
  rw [measureReal_def, hset, Measure.infinitePi_pi (fun _ : Fin m ↦ fairBitMeasure)
      (fun i _ ↦ measurableSet_singleton (w i)), ENNReal.toReal_prod]
  simp only [← measureReal_def, fairBitMeasure_real_singleton, prod_const, card_univ,
    Fintype.card_fin, one_div, inv_pow]

private def fairWordStream (m : ℕ) : Measure (ℕ → Hypercube m) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairWord m)

private instance (m : ℕ) : IsProbabilityMeasure (fairWordStream m) := by
  unfold fairWordStream
  infer_instance

/-- Indicator that an observed finite block is the specified word. -/
def wordHit {m : ℕ} (w v : Hypercube m) : ℝ := if v = w then 1 else 0

private theorem ae_wordStream_frequency {m : ℕ} (w : Hypercube m) :
    ∀ᵐ u ∂fairWordStream m,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w (u k)) / n)
        atTop (𝓝 (1 / (2 : ℝ) ^ m)) := by
  let X (k : ℕ) (u : ℕ → Hypercube m) := wordHit w (u k)
  have hw : Measurable (wordHit w) := measurable_of_countable _
  have hX (k : ℕ) : Measurable (X k) := hw.comp (measurable_pi_apply k)
  have hbounded : Integrable (X 0) (fairWordStream m) := by
    apply (integrable_const (1 : ℝ)).mono' (hX 0).aestronglyMeasurable
    exact ae_of_all _ (fun u ↦ by dsimp [X, wordHit]; split <;> simp)
  have hInd : iIndepFun X (fairWordStream m) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairWord m) (X := fun _ ↦ wordHit w) (fun _ ↦ hw)
  have hmap (k : ℕ) : (fairWordStream m).map (X k) = (fairWord m).map (wordHit w) := by
    unfold fairWordStream
    change (Measure.infinitePi _).map (wordHit w ∘ fun u : ℕ → Hypercube m ↦ u k) = _
    rw [← Measure.map_map hw (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hIdent (k : ℕ) : IdentDistrib (X k) (X 0) (fairWordStream m) (fairWordStream m) :=
    ⟨(hX k).aemeasurable, (hX 0).aemeasurable, (hmap k).trans (hmap 0).symm⟩
  have hmean : (∫ u, X 0 u ∂fairWordStream m) = 1 / (2 : ℝ) ^ m := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hw.aestronglyMeasurable]
    unfold fairWordStream
    rw [Measure.infinitePi_map_eval]
    have heq : wordHit w = ({w} : Set (Hypercube m)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      simp [wordHit, Set.indicator]
    rw [heq, integral_indicator_const _ (measurableSet_singleton _),
      smul_eq_mul, mul_one, fairWord_real_singleton]
  simpa only [hmean] using
    (strong_law_ae_real X hbounded (fun _ _ h ↦ hInd.indepFun h) hIdent)

private theorem map_fairBilateral_wordStream {m : ℕ} (f : ℕ × Fin m → ℤ)
    (hf : Function.Injective f) :
    fairBilateral.map (fun ω i j ↦ ω (f (i, j))) = fairWordStream m := by
  let g : (ℤ → Bool) → (ℕ × Fin m → Bool) := fun ω ij ↦ ω (f ij)
  have hg : Measurable g := measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)
  let c := MeasurableEquiv.curry ℕ (Fin m) Bool
  change fairBilateral.map (c ∘ g) = _
  rw [← Measure.map_map c.measurable hg]
  unfold fairBilateral fairWordStream fairWord
  rw [Measure.map_infinitePi_infinitePi_of_inj hf]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) ↦ fairBitMeasure)

private theorem ae_disjoint_word_frequency {m : ℕ} (w : Hypercube m)
    (f : ℕ × Fin m → ℤ) (hf : Function.Injective f) :
    ∀ᵐ ω ∂fairBilateral,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w (fun j ↦ ω (f (k, j)))) / n)
        atTop (𝓝 (1 / (2 : ℝ) ^ m)) := by
  have h : Measurable (fun (ω : ℤ → Bool) (i : ℕ) (j : Fin m) ↦ ω (f (i, j))) :=
    measurable_pi_iff.mpr (fun _ ↦ measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _))
  have ha := ae_wordStream_frequency w
  rw [← map_fairBilateral_wordStream f hf] at ha
  exact ae_of_ae_map h.aemeasurable ha

private theorem sum_range_mul_eq_sum_residues (a : ℕ → ℝ) (m n : ℕ) :
    ∑ k ∈ range (n * m), a k = ∑ r : Fin m, ∑ k ∈ range n, a (k * m + r.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, ← Fin.sum_univ_eq_sum_range]
    simp only [sum_range_succ, sum_add_distrib]

private theorem average_tendsto_of_residue_averages {a : ℕ → ℝ} {c : ℝ} {m : ℕ}
    (hm : 0 < m) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (h : ∀ r : Fin m, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, a (k * m + r.val)) / n)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, a k) / n) atTop (𝓝 c) := by
  let S (n : ℕ) := ∑ k ∈ range n, a k
  let F (n : ℕ) := S n / n
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hsum := tendsto_finsetSum (s := (univ : Finset (Fin m))) (fun i _ ↦ h i)
  have hmultiples : Tendsto (fun n : ℕ ↦ F (n * m)) atTop (𝓝 c) := by
    have hh := hsum.div_const (m : ℝ)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ c hm'] at hh
    apply hh.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [F, S, sum_range_mul_eq_sum_residues, Nat.cast_mul,
      Finset.sum_div, div_div]
  have hquot : Tendsto (fun n : ℕ ↦ n / m) atTop atTop := Nat.tendsto_div_const_atTop hm.ne'
  have hsubseq := hmultiples.comp hquot
  have hrem : Tendsto (fun n : ℕ ↦ ((n % m : ℕ) : ℝ) / n) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hm
  have hratio : Tendsto (fun n : ℕ ↦ ((n / m * m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hrem
    rw [sub_zero] at h1
    apply h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he : ((n / m * m : ℕ) : ℝ) + (n % m : ℕ) = n := by
      exact_mod_cast (show n / m * m + n % m = n by rw [Nat.mul_comm, Nat.div_add_mod])
    have hn' : (n : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hn').2
    field_simp
    linarith
  have hbase : Tendsto (fun n : ℕ ↦ S (n / m * m) / n) atTop (𝓝 c) := by
    have hh := hsubseq.mul hratio
    rw [mul_one] at hh
    apply hh.congr' (Eventually.of_forall fun n ↦ ?_)
    change (S (n / m * m) / ((n / m * m : ℕ) : ℝ)) *
      (((n / m * m : ℕ) : ℝ) / n) = _
    by_cases hz : ((n / m * m : ℕ) : ℝ) = 0
    · have hz' : n / m * m = 0 := by exact_mod_cast hz
      simp [hz', S]
    · rw [div_mul_div_comm, mul_comm (S (n / m * m)),
        mul_div_mul_left _ _ hz]
  have hsplit (n : ℕ) :
      S n = S (n / m * m) + ∑ k ∈ range (n % m), a (n / m * m + k) := by
    have he : n / m * m + n % m = n := by rw [Nat.mul_comm, Nat.div_add_mod]
    unfold S
    conv_lhs => rw [← he, sum_range_add]
  have ht : Tendsto (fun n : ℕ ↦ (S n - S (n / m * m)) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
    · intro n
      have hnon : 0 ≤ ∑ k ∈ range (n % m), a (n / m * m + k) :=
        Finset.sum_nonneg fun k _ ↦ (ha _).1
      exact div_nonneg (by linarith [hsplit n]) (Nat.cast_nonneg _)
    · intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [hsplit n, add_sub_cancel_left]
      calc
        _ ≤ ∑ _k ∈ range (n % m), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ (ha _).2
        _ = _ := by simp
  have hfinal := hbase.add ht
  rw [add_zero] at hfinal
  exact hfinal.congr' (Eventually.of_forall fun n ↦ by
    change S (n / m * m) / n + (S n - S (n / m * m)) / n = S n / n
    rw [← add_div]
    congr 1
    ring)

/-- Word of length `m` starting at integer index `j` in a bilateral bit sequence. -/
def bilateralWordAt (ω : ℤ → Bool) (m : ℕ) (j : ℤ) : Hypercube m :=
  fun k ↦ ω (j + (k.val : ℤ))

/-- Start indices in the forward or backward direction from an origin. -/
def directedWordStart (forward : Bool) (origin : ℤ) (k : ℕ) : ℤ :=
  if forward then origin + (k : ℤ) else origin - (k : ℤ)

private theorem disjoint_residue_word_positions {m : ℕ} (r : Fin m) (forward : Bool)
    (origin : ℤ) :
    Function.Injective (fun ij : ℕ × Fin m ↦
      directedWordStart forward origin (ij.1 * m + r.val) + (ij.2.val : ℤ)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have ha (hab : a < b) : a * m + m ≤ b * m := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right m hab
  have hb (hba : b < a) : b * m + m ≤ a * m := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right m hba
  have hi := i.isLt
  have hj := j.isLt
  dsimp at h
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hmul := ha hlt
      cases forward with
      | false => simp only [directedWordStart, Bool.false_eq_true, ↓reduceIte] at h; omega
      | true => simp only [directedWordStart, ↓reduceIte] at h; omega
    · exact heq
    · have hmul := hb hgt
      cases forward with
      | false => simp only [directedWordStart, Bool.false_eq_true, ↓reduceIte] at h; omega
      | true => simp only [directedWordStart, ↓reduceIte] at h; omega
  subst b
  have hij : i = j := by
    apply Fin.ext
    omega
  subst j
  rfl

private theorem ae_directed_word_frequency (m : ℕ) (w : Hypercube m)
    (forward : Bool) (origin : ℤ) :
    ∀ᵐ ω ∂fairBilateral, Tendsto
      (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w
        (bilateralWordAt ω m (directedWordStart forward origin k))) / n)
      atTop (𝓝 (1 / (2 : ℝ) ^ m)) := by
  by_cases hm : 0 < m
  · have hres (r : Fin m) := ae_disjoint_word_frequency w _
      (disjoint_residue_word_positions r forward origin)
    filter_upwards [ae_all_iff.2 hres] with ω hω
    apply average_tendsto_of_residue_averages hm
    · intro k
      unfold wordHit
      split <;> norm_num
    · exact hω
  · have hm0 : m = 0 := by omega
    subst m
    apply ae_of_all
    intro ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hw (k : ℕ) : bilateralWordAt ω 0 (directedWordStart forward origin k) = w := by
      ext i
      exact Fin.elim0 i
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [wordHit, hw, hn']

/-- One fixed bilateral bit sequence has the exact fair word frequencies simultaneously
for all finite words, both directions, and every integer choice of origin. -/
theorem exists_bilateral_word_frequencies :
    ∃ ω : ℤ → Bool, ∀ (m : ℕ) (w : Hypercube m) (forward : Bool) (origin : ℤ),
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w
        (bilateralWordAt ω m (directedWordStart forward origin k))) / n)
        atTop (𝓝 (1 / (2 : ℝ) ^ m)) := by
  have h := ae_all_iff.2 (fun m ↦ ae_all_iff.2 (fun w ↦ ae_all_iff.2
    (fun forward ↦ ae_all_iff.2 (ae_directed_word_frequency m w forward))))
  exact h.exists

/-- A word with the fair limiting frequency must occur in the chosen scan. -/
theorem exists_word_at_of_frequency {ω : ℤ → Bool} {m : ℕ} {w : Hypercube m}
    {forward : Bool} {origin : ℤ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w
      (bilateralWordAt ω m (directedWordStart forward origin k))) / n)
      atTop (𝓝 (1 / (2 : ℝ) ^ m))) :
    ∃ k, bilateralWordAt ω m (directedWordStart forward origin k) = w := by
  by_contra! hmiss
  have hzero : (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w
        (bilateralWordAt ω m (directedWordStart forward origin k))) / n) =
      fun _ => (0 : ℝ) := by
    funext n
    simp [wordHit, hmiss]
  rw [hzero] at h
  have hbad := tendsto_nhds_unique h tendsto_const_nhds
  exact (show (1 / (2 : ℝ) ^ m) ≠ 0 by positivity) hbad

/-- Word-frequency convergence averages every real function of the same finite word. -/
theorem tendsto_wordObservable_of_frequencies {m : ℕ} (b : ℕ → Hypercube m)
    (h : ∀ w : Hypercube m, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w (b k)) / n)
      atTop (𝓝 (1 / (2 : ℝ) ^ m))) (φ : Hypercube m → ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, φ (b k)) / n) atTop (𝓝 (bernoulliMean m φ)) := by
  have hsum := tendsto_finsetSum (s := (univ : Finset (Hypercube m)))
    (fun w _ ↦ (tendsto_const_nhds (x := φ w)).mul (h w))
  simp only [mul_one_div, ← sum_div] at hsum
  change Tendsto _ atTop (𝓝 (bernoulliMean m φ)) at hsum
  apply hsum.congr' (Eventually.of_forall fun n ↦ ?_)
  change (∑ w : Hypercube m, φ w * ((∑ k ∈ range n, wordHit w (b k)) / n)) = _
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp [wordHit, mul_ite]

end FiniteAffineJamming
