import FiniteAffineJamming.LayerReindexing
import FiniteAffineJamming.BilateralWordFrequency
import FiniteAffineJamming.SlabMoments

/-!
# Per-layer averages on a single fixed bilateral packing

The finite-word averages apply to the exact integrated observables of the slabs of this
packing, simultaneously for all radii and all real observables of the count.
-/

open scoped Topology
open Filter Finset

noncomputable section

namespace FiniteAffineJamming

/-- Mean contribution per gap of the finite-word slab observable before length normalization. -/
def meanSlabObservable (R : ℝ) (φ : ℕ → ℝ) : ℝ :=
  (bernoulliMean (horizonN R) (fun w ↦ slabObservable (slabWordStack .T w) R φ) +
   bernoulliMean (horizonN R) (fun w ↦ slabObservable (slabWordStack .O w) R φ)) / 2

private def splitWord (N : ℕ) : Hypercube (N + 1) ≃ Bool × Hypercube N where
  toFun w := (w 0, fun i ↦ w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cons_succ ..) i
  right_inv p := by rcases p with ⟨b,w⟩; simp

private theorem bernoulliMean_splitWord (N : ℕ) (F : Bool → Hypercube N → ℝ) :
    bernoulliMean (N + 1) (fun w ↦ F (w 0) (fun i ↦ w i.succ)) =
      (bernoulliMean N (F true) + bernoulliMean N (F false)) / 2 := by
  unfold bernoulliMean
  rw [show (∑ w : Hypercube (N + 1), F (w 0) (fun i ↦ w i.succ)) =
      ∑ p : Bool × Hypercube N, F p.1 p.2 from
        (splitWord N).sum_comp (fun p ↦ F p.1 p.2)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ, add_comm]
  ring

/-- Every finite word occurs wholly above or below any prescribed layer bound. -/
def HasCofinalLayerWords (ξ : ℤ → LayerType) : Prop :=
  ∀ (m : ℕ) (w : Fin m → LayerType) (A : ℤ),
    (∃ n, A ≤ n ∧ ∀ i : Fin m, ξ (n + (i.val : ℤ)) = w i) ∧
    (∃ n, n + (m : ℤ) ≤ A ∧ ∀ i : Fin m, ξ (n + (i.val : ℤ)) = w i)

private theorem hasCofinalLayerWords_of_frequencies (ω : ℤ → Bool)
    (hω : ∀ (m : ℕ) (w : Hypercube m) (forward : Bool) (origin : ℤ),
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, wordHit w
        (bilateralWordAt ω m (directedWordStart forward origin k))) / n)
        atTop (𝓝 (1 / (2 : ℝ) ^ m))) :
    HasCofinalLayerWords (fun i ↦ layerTypeOfBit (ω i)) := by
  intro m w A
  let b : Hypercube m := fun i => match w i with | .T => true | .O => false
  have hb (i : Fin m) : layerTypeOfBit (b i) = w i := by
    cases hw : w i <;> simp [b, hw, layerTypeOfBit]
  have hit (forward : Bool) (origin : ℤ) :
      ∃ k, ∀ i : Fin m, layerTypeOfBit
        (ω (directedWordStart forward origin k + (i.val : ℤ))) = w i := by
    obtain ⟨k,hk⟩ := exists_word_at_of_frequency (hω m b forward origin)
    exact ⟨k, fun i => (congrArg layerTypeOfBit (congrFun hk i)).trans (hb i)⟩
  constructor
  · obtain ⟨k,hk⟩ := hit true A
    exact ⟨directedWordStart true A k, by simp only [directedWordStart, ↓reduceIte]; omega, hk⟩
  · obtain ⟨k,hk⟩ := hit false (A - (m : ℤ))
    exact ⟨directedWordStart false (A - (m : ℤ)) k, by simp only [directedWordStart, Bool.false_eq_true, ↓reduceIte]; omega, hk⟩

/-- The same fixed stack realizes the finite-word slab averages in both directions,
for every radius and any real-valued function of the actual count. Each sample indexed
by a starting layer integrates the gap immediately above that layer. -/
theorem exists_stack_slabAverages_and_gapAverages_with_cofinal_words :
    ∃ ξ : ℤ → LayerType, HasCofinalLayerWords ξ ∧
      (∀ (R : ℝ) (φ : ℕ → ℝ) (forward : Bool) (origin : ℤ),
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ range n, slabObservable
          (shiftLayers ξ (directedWordStart forward origin k + 1)) R φ) / n)
        atTop (𝓝 (meanSlabObservable R φ))) ∧
      (∀ (forward : Bool) (origin : ℤ), Tendsto (fun n : ℕ ↦
        (∑ k ∈ range n, layerHeight (ξ (directedWordStart forward origin k))) / n)
        atTop (𝓝 meanGap)) := by
  obtain ⟨ω, hω⟩ := exists_bilateral_word_frequencies
  let ξ : ℤ → LayerType := fun i ↦ layerTypeOfBit (ω i)
  refine ⟨ξ, hasCofinalLayerWords_of_frequencies ω hω, ?_, ?_⟩
  swap
  · intro forward origin
    let b (k : ℕ) := bilateralWordAt ω 1 (directedWordStart forward origin k)
    have h := tendsto_wordObservable_of_frequencies b (fun w ↦ hω 1 w forward origin)
      (fun w ↦ layerHeight (layerTypeOfBit (w 0)))
    have hm : bernoulliMean 1 (fun (w : Hypercube 1) ↦ layerHeight (layerTypeOfBit (w 0))) =
        meanGap := by
      rw [bernoulliMean_splitWord 0 (fun v _ ↦ layerHeight (layerTypeOfBit v)),
        bernoulliMean_const, bernoulliMean_const]
      rfl
    rw [hm] at h
    simpa only [b, bilateralWordAt, Fin.val_zero, Nat.cast_zero, add_zero] using h
  intro R φ forward origin
  let N := horizonN R
  let b (k : ℕ) := bilateralWordAt ω (N + 1) (directedWordStart forward origin k)
  let F (bit : Bool) (w : Hypercube N) := slabObservable (slabWordStack (layerTypeOfBit bit) w) R φ
  let G : Hypercube (N + 1) → ℝ := fun w ↦ F (w 0) (fun i ↦ w i.succ)
  have h := tendsto_wordObservable_of_frequencies b (fun w ↦ hω (N + 1) w forward origin) G
  have hmean : bernoulliMean (N + 1) G = meanSlabObservable R φ :=
    bernoulliMean_splitWord N F
  rw [hmean] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  apply congrArg (fun s : ℝ ↦ s / (n : ℝ))
  apply sum_congr rfl
  intro k _
  let o := directedWordStart forward origin k
  have hbzero : shiftLayers ξ (o + 1) (-1) = layerTypeOfBit (b k 0) := by
    simp [shiftLayers, ξ, b, bilateralWordAt, o]
  have hbf (i : Fin N) : shiftLayers ξ (o + 1) (i.val : ℤ) =
      layerTypeOfBit (b k i.succ) := by
    simp [shiftLayers, ξ, b, bilateralWordAt, o]
    ac_rfl
  change F (b k 0) (fun i ↦ b k i.succ) = slabObservable (shiftLayers ξ (o + 1)) R φ
  have he := slabObservable_eq_slabWordStack (shiftLayers ξ (o + 1)) R φ
    (fun i ↦ b k i.succ) hbf
  rw [hbzero] at he
  exact he.symm

end FiniteAffineJamming
