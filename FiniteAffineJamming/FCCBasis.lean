-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.Rigidity

/-! FCC basis labels and their unit contact steps. -/

noncomputable section

namespace FiniteAffineJamming

/-- Basis coordinates `m = (m₁, m₂, m₃) ∈ ℤ³` for the 3D FCC lattice via
`p = m₁ a₁ + m₂ a₂ + m₃ a₃`, where `a₁=(1,1,0)/√2, a₂=(1,0,1)/√2, a₃=(0,1,1)/√2`. -/
abbrev HIdx := ℤ × ℤ × ℤ

/-- Physical embedding of basis coordinates `m ∈ ℤ³` into `ℝ³`. -/
def basisEmbed3 (m : HIdx) : Vec3 :=
  ( ((m.1 + m.2.1 : ℤ) : ℝ) / Real.sqrt 2,
    ((m.1 + m.2.2 : ℤ) : ℝ) / Real.sqrt 2,
    ((m.2.1 + m.2.2 : ℤ) : ℝ) / Real.sqrt 2 )

/-- Physical 4D position of label `(n, m) ∈ ℤ × HIdx` in stack `ξ`. -/
def centerByBasis (ξ : ℤ → LayerType) (n : ℤ) (m : HIdx) : Vec4 :=
  let x := basisEmbed3 m
  let s := cumShift ξ n
  (x.1 + s.1, x.2.1 + s.2.1, x.2.2 + s.2.2, cumHeight ξ n)

/-- Bijection between `HIdx = ℤ³` and `FCCPoint` (`i + j + k` even). -/
def hidxToFCC (m : HIdx) : FCCPoint where
  i := m.1 + m.2.1
  j := m.1 + m.2.2
  k := m.2.1 + m.2.2
  even_sum := ⟨m.1 + m.2.1 + m.2.2, by ring⟩

def fccToHIdx (p : FCCPoint) : HIdx :=
  ( (p.i + p.j - p.k) / 2, (p.i + p.k - p.j) / 2, (p.j + p.k - p.i) / 2 )

lemma hidxToFCC_left_inv (m : HIdx) : fccToHIdx (hidxToFCC m) = m := by
  unfold fccToHIdx hidxToFCC
  rcases m with ⟨m1, m2, m3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> omega

lemma hidxToFCC_right_inv (p : FCCPoint) : hidxToFCC (fccToHIdx p) = p := by
  cases p with
  | mk i j k hev =>
    rcases hev with ⟨s, hs⟩
    have hi : (i + j - k) / 2 + (i + k - j) / 2 = i := by omega
    have hj : (i + j - k) / 2 + (j + k - i) / 2 = j := by omega
    have hk : (i + k - j) / 2 + (j + k - i) / 2 = k := by omega
    dsimp [hidxToFCC, fccToHIdx]
    simp only [hi, hj, hk]

/-- Horizontal step map on `HIdx = ℤ³` for the 6 intra-layer contact directions. -/
def stepIntraZ (m : HIdx) : Fin 6 → HIdx
  | 0 => (m.1 + 1, m.2.1, m.2.2)
  | 1 => (m.1, m.2.1 + 1, m.2.2 - 1)
  | 2 => (m.1, m.2.1 + 1, m.2.2)
  | 3 => (m.1 + 1, m.2.1, m.2.2 - 1)
  | 4 => (m.1, m.2.1, m.2.2 + 1)
  | 5 => (m.1 + 1, m.2.1 - 1, m.2.2)

def stepInterTZ (m : HIdx) : Fin 4 → HIdx
  | 0 => m
  | 1 => (m.1 - 1, m.2.1, m.2.2)
  | 2 => (m.1, m.2.1 - 1, m.2.2)
  | 3 => (m.1, m.2.1, m.2.2 - 1)

def stepInterOZ (m : HIdx) : Fin 6 → HIdx
  | 0 => m
  | 1 => (m.1 - 1, m.2.1 - 1, m.2.2 + 1)
  | 2 => (m.1, m.2.1 - 1, m.2.2 + 1)
  | 3 => (m.1 - 1, m.2.1, m.2.2)
  | 4 => (m.1 - 1, m.2.1, m.2.2 + 1)
  | 5 => (m.1, m.2.1 - 1, m.2.2)

/-- Exact geometric verification that `centerByBasis` differences match `intraContacts`,
`interContactsT`, and `interContactsO`. -/
lemma centerByBasis_stepIntra (ξ : ℤ → LayerType) (n : ℤ) (m : HIdx) (k : Fin 6) :
    sub4 (centerByBasis ξ n (stepIntraZ m k)) (centerByBasis ξ n m) = intraContacts k := by
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  fin_cases k <;> unfold sub4 centerByBasis basisEmbed3 stepIntraZ intraContacts <;>
    push_cast <;> ext <;> dsimp <;> field_simp [hne2] <;> ring

lemma centerByBasis_stepInterT (ξ : ℤ → LayerType) {n : ℤ} (hT : ξ n = .T) (m : HIdx) (ℓ : Fin 4) :
    sub4 (centerByBasis ξ (n + 1) (stepInterTZ m ℓ)) (centerByBasis ξ n m) = interContactsT ℓ := by
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hs := cumShift_succ ξ n
  have hz := cumHeight_succ ξ n
  rw [hT] at hs hz
  fin_cases ℓ <;> unfold sub4 centerByBasis basisEmbed3 stepInterTZ interContactsT <;>
    rw [hs, hz] <;> unfold add3 layerShift <;> push_cast <;>
    refine Prod.ext (by dsimp; field_simp [hne2]; ring)
      (Prod.ext (by dsimp; field_simp [hne2]; ring)
        (Prod.ext (by dsimp; field_simp [hne2]; ring) (by dsimp; ring)))

lemma centerByBasis_stepInterO (ξ : ℤ → LayerType) {n : ℤ} (hO : ξ n = .O) (m : HIdx) (ℓ : Fin 6) :
    sub4 (centerByBasis ξ (n + 1) (stepInterOZ m ℓ)) (centerByBasis ξ n m) = interContactsO ℓ := by
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hs := cumShift_succ ξ n
  have hz := cumHeight_succ ξ n
  rw [hO] at hs hz
  fin_cases ℓ <;> unfold sub4 centerByBasis basisEmbed3 stepInterOZ interContactsO <;>
    rw [hs, hz] <;> unfold add3 layerShift <;> push_cast <;>
    refine Prod.ext (by dsimp; field_simp [hne2]; ring)
      (Prod.ext (by dsimp; field_simp [hne2]; ring)
        (Prod.ext (by dsimp; field_simp [hne2]; ring) (by dsimp; ring)))

end FiniteAffineJamming
