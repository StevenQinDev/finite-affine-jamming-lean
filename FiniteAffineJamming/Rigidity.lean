-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.Saturation

/-!
# Contact weights and periodic contact steps

The positive weights in `stressWeight` give the isotropy identities
`stress_isotropic_T` and `stress_isotropic_O`. The periodic contact steps
are used in the supercell rigidity proof in `FiniteAffineJamming.SupercellJamming`.
-/

noncomputable section

namespace FiniteAffineJamming

/-- A 4×4 symmetric strain matrix `E ∈ Sym₄(ℝ)` represented by its 10 independent components:
diagonal `(e11, e22, e33, e44)` and off-diagonal `(e12, e13, e14, e23, e24, e34)`. -/
@[ext]
structure Sym4 where
  e11 : ℝ
  e22 : ℝ
  e33 : ℝ
  e44 : ℝ
  e12 : ℝ
  e13 : ℝ
  e14 : ℝ
  e23 : ℝ
  e24 : ℝ
  e34 : ℝ

/-- Zero symmetric strain matrix. -/
def Sym4.zero : Sym4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Trace of `E ∈ Sym₄(ℝ)` (first-order volume change rate). -/
def Sym4.trace (E : Sym4) : ℝ := E.e11 + E.e22 + E.e33 + E.e44

/-- Quadratic form `vᵀ E v` for `v ∈ ℝ⁴` and `E ∈ Sym₄(ℝ)`. -/
def Sym4.quad (E : Sym4) (v : Vec4) : ℝ :=
  let (x1, x2, x3, x4) := v
  E.e11 * x1 ^ 2 + E.e22 * x2 ^ 2 + E.e33 * x3 ^ 2 + E.e44 * x4 ^ 2 +
  2 * E.e12 * x1 * x2 + 2 * E.e13 * x1 * x3 + 2 * E.e14 * x1 * x4 +
  2 * E.e23 * x2 * x3 + 2 * E.e24 * x2 * x4 + 2 * E.e34 * x3 * x4

/-- The 6 undirected intra-layer nearest-neighbor unit contact vectors `(q, 0) ∈ ℝ⁴` of 3D FCC. -/
def intraContacts : Fin 6 → Vec4
  | 0 => (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0)
  | 1 => (1 / Real.sqrt 2, -1 / Real.sqrt 2, 0, 0)
  | 2 => (1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0)
  | 3 => (1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0)
  | 4 => (0, 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0)
  | 5 => (0, 1 / Real.sqrt 2, -1 / Real.sqrt 2, 0)

/-- The 4 inter-layer unit contact vectors `(r_ℓ, h_T) ∈ ℝ⁴` for a tetrahedral (`T`) interface. -/
def interContactsT : Fin 4 → Vec4
  | 0 => ( 1 / (2 * Real.sqrt 2),  1 / (2 * Real.sqrt 2),  1 / (2 * Real.sqrt 2), layerHeight .T)
  | 1 => (-1 / (2 * Real.sqrt 2), -1 / (2 * Real.sqrt 2),  1 / (2 * Real.sqrt 2), layerHeight .T)
  | 2 => (-1 / (2 * Real.sqrt 2),  1 / (2 * Real.sqrt 2), -1 / (2 * Real.sqrt 2), layerHeight .T)
  | 3 => ( 1 / (2 * Real.sqrt 2), -1 / (2 * Real.sqrt 2), -1 / (2 * Real.sqrt 2), layerHeight .T)

/-- The 6 inter-layer unit contact vectors `(r_ℓ, h_O) ∈ ℝ⁴` for an octahedral (`O`) interface. -/
def interContactsO : Fin 6 → Vec4
  | 0 => ( 1 / Real.sqrt 2, 0, 0, layerHeight .O)
  | 1 => (-1 / Real.sqrt 2, 0, 0, layerHeight .O)
  | 2 => (0,  1 / Real.sqrt 2, 0, layerHeight .O)
  | 3 => (0, -1 / Real.sqrt 2, 0, layerHeight .O)
  | 4 => (0, 0,  1 / Real.sqrt 2, layerHeight .O)
  | 5 => (0, 0, -1 / Real.sqrt 2, layerHeight .O)

/-- Explicitly strictly positive equilibrium contact weight for each layer type:
* `stressWeight T = 1 / (4 * h_T) = 1 / √10 > 0`
* `stressWeight O = 1 / (6 * h_O) = √2 / 6 > 0` -/
def stressWeight : LayerType → ℝ
  | .T => 1 / (4 * layerHeight .T)
  | .O => 1 / (6 * layerHeight .O)

lemma stressWeight_pos (t : LayerType) : 0 < stressWeight t := by
  cases t <;> unfold stressWeight <;> have h := layerHeight_pos .T <;> have h2 := layerHeight_pos .O <;> positivity

/-- Every intra-layer contact vector has unit length (`‖v‖² = 1`). -/
theorem intraContacts_unit (k : Fin 6) : distSq4 (intraContacts k) (0, 0, 0, 0) = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  fin_cases k <;> unfold distSq4 intraContacts <;> field_simp [hne] <;> rw [hs2] <;> ring

/-- Every `T`-interface contact vector has unit length (`‖v‖² = 1`). -/
theorem interContactsT_unit (k : Fin 4) : distSq4 (interContactsT k) (0, 0, 0, 0) = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hhT : layerHeight .T ^ 2 = 5 / 8 := layerHeight_sq_T
  fin_cases k <;> unfold distSq4 interContactsT <;> simp only [sub_zero] <;> field_simp [hne] <;> (rw [hs2, hhT]; ring)

/-- Every `O`-interface contact vector has unit length (`‖v‖² = 1`). -/
theorem interContactsO_unit (k : Fin 6) : distSq4 (interContactsO k) (0, 0, 0, 0) = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hhO : layerHeight .O ^ 2 = 1 / 2 := layerHeight_sq_O
  fin_cases k <;> unfold distSq4 interContactsO <;> simp only [sub_zero] <;> field_simp [hne] <;> (rw [hs2, hhO]; ring)

/-- **Sum of Intra-Layer Quadratic Forms**:
`∑_{k=0}^5 (intraContacts k)ᵀ E (intraContacts k) = 2 * (E.e11 + E.e22 + E.e33)`. -/
theorem sum_intraContacts_quad (E : Sym4) :
    (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k))
    = 2 * (E.e11 + E.e22 + E.e33) := by
  rw [Fin.sum_univ_six]
  unfold Sym4.quad intraContacts
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  field_simp [hne]
  rw [hs2]
  ring

/-- **Exact Layer-Wise Isotropic Stress Identity for Tetrahedral (`T`) Layers**:
Weighting the 6 intra-layer contacts and 4 `T`-interface contacts equally by `stressWeight T > 0`
yields `h_T * tr(E)` for every symmetric matrix `E ∈ Sym₄(ℝ)`, proving `Σ_T = h_T * I_4`. -/
theorem stress_isotropic_T (E : Sym4) :
    stressWeight .T * (
      (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k)) +
      (Finset.univ : Finset (Fin 4)).sum (fun ℓ => Sym4.quad E (interContactsT ℓ))
    ) = layerHeight .T * E.trace := by
  rw [sum_intraContacts_quad, Fin.sum_univ_four]
  unfold stressWeight Sym4.quad Sym4.trace interContactsT
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hhT_pos : 0 < layerHeight .T := layerHeight_pos .T
  have hhT_ne : layerHeight .T ≠ 0 := ne_of_gt hhT_pos
  have hhT_sq : layerHeight .T ^ 2 = 5 / 8 := layerHeight_sq_T
  field_simp [hne2, hhT_ne]
  rw [hs2, hhT_sq]
  ring

/-- **Exact Layer-Wise Isotropic Stress Identity for Octahedral (`O`) Layers**:
Weighting the 6 intra-layer contacts and 6 `O`-interface contacts equally by `stressWeight O > 0`
yields `h_O * tr(E)` for every symmetric matrix `E ∈ Sym₄(ℝ)`, proving `Σ_O = h_O * I_4`. -/
theorem stress_isotropic_O (E : Sym4) :
    stressWeight .O * (
      (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k)) +
      (Finset.univ : Finset (Fin 6)).sum (fun ℓ => Sym4.quad E (interContactsO ℓ))
    ) = layerHeight .O * E.trace := by
  rw [sum_intraContacts_quad, Fin.sum_univ_six]
  unfold stressWeight Sym4.quad Sym4.trace interContactsO
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  have hhO_pos : 0 < layerHeight .O := layerHeight_pos .O
  have hhO_ne : layerHeight .O ≠ 0 := ne_of_gt hhO_pos
  have hhO_sq : layerHeight .O ^ 2 = 1 / 2 := layerHeight_sq_O
  field_simp [hne2, hhO_ne]
  rw [hs2, hhO_sq]
  ring

/-- **Completeness of the 6 Intra-Layer Contact Directions on ℝ³ Symmetric Matrices**:
If `qᵀ E q = 0` for all 6 FCC intra-layer directions, then `E.e11 = E.e22 = E.e33 = E.e12 = E.e13 = E.e23 = 0`. -/
theorem sym3_zero_of_intraContacts_quad_zero {E : Sym4}
    (h : ∀ k : Fin 6, Sym4.quad E (intraContacts k) = 0) :
    E.e11 = 0 ∧ E.e22 = 0 ∧ E.e33 = 0 ∧ E.e12 = 0 ∧ E.e13 = 0 ∧ E.e23 = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  unfold Sym4.quad intraContacts at h0 h1 h2 h3 h4 h5
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  field_simp [hne] at h0 h1 h2 h3 h4 h5
  rw [hs2] at h0 h1 h2 h3 h4 h5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-!
## Arbitrary-Supercell Periodic Strict Jamming

We parameterize the 3D FCC lattice `FCCPoint` by its standard ℤ³ basis:
`a₁ = (1, 1, 0)`, `a₂ = (1, 0, 1)`, `a₃ = (0, 1, 1)`.
Every `p : FCCPoint` corresponds uniquely to `(n₁, n₂, n₃) ∈ ℤ³` via
`p = n₁ a₁ + n₂ a₂ + n₃ a₃`.

Consider ANY finite supercell with positive periods `M ≥ 1` (vertical stacking period)
and `L₁, L₂, L₃ ≥ 1` (horizontal sublattice supercell periods), i.e., vertices in
`SuperCell := Fin M × ZMod L₁ × ZMod L₂ × ZMod L₃`.
-/

/-- Supercell vertex index for arbitrary periods `M, L₁, L₂, L₃ ≥ 1`. -/
abbrev SuperCell (M L1 L2 L3 : ℕ) := Fin M × ZMod L1 × ZMod L2 × ZMod L3

/-- Step along the 6 intra-layer FCC nearest-neighbor directions in `(a₁, a₂, a₃)` basis coordinates:
* `0`: `(1, 1, 0) = a₁`            → `(+1, 0, 0)`
* `1`: `(1, -1, 0) = a₂ - a₃`      → `(0, +1, -1)`
* `2`: `(1, 0, 1) = a₂`            → `(0, +1, 0)`
* `3`: `(1, 0, -1) = a₁ - a₃`      → `(+1, 0, -1)`
* `4`: `(0, 1, 1) = a₃`            → `(0, 0, +1)`
* `5`: `(0, 1, -1) = a₁ - a₂`      → `(+1, -1, 0)` -/
def stepIntra {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) :
    Fin 6 → (ZMod L1 × ZMod L2 × ZMod L3)
  | 0 => (x.1 + 1, x.2.1, x.2.2)
  | 1 => (x.1, x.2.1 + 1, x.2.2 - 1)
  | 2 => (x.1, x.2.1 + 1, x.2.2)
  | 3 => (x.1 + 1, x.2.1, x.2.2 - 1)
  | 4 => (x.1, x.2.1, x.2.2 + 1)
  | 5 => (x.1 + 1, x.2.1 - 1, x.2.2)

/-- Each `stepIntra · k` is a bijection on `ZMod L₁ × ZMod L₂ × ZMod L₃`. -/
def stepIntraEquiv (L1 L2 L3 : ℕ) (k : Fin 6) :
    (ZMod L1 × ZMod L2 × ZMod L3) ≃ (ZMod L1 × ZMod L2 × ZMod L3) :=
  match k with
  | 0 =>
    { toFun := fun x => (x.1 + 1, x.2.1, x.2.2)
      invFun := fun x => (x.1 - 1, x.2.1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 1 =>
    { toFun := fun x => (x.1, x.2.1 + 1, x.2.2 - 1)
      invFun := fun x => (x.1, x.2.1 - 1, x.2.2 + 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 2 =>
    { toFun := fun x => (x.1, x.2.1 + 1, x.2.2)
      invFun := fun x => (x.1, x.2.1 - 1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 3 =>
    { toFun := fun x => (x.1 + 1, x.2.1, x.2.2 - 1)
      invFun := fun x => (x.1 - 1, x.2.1, x.2.2 + 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 4 =>
    { toFun := fun x => (x.1, x.2.1, x.2.2 + 1)
      invFun := fun x => (x.1, x.2.1, x.2.2 - 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 5 =>
    { toFun := fun x => (x.1 + 1, x.2.1 - 1, x.2.2)
      invFun := fun x => (x.1 - 1, x.2.1 + 1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

lemma stepIntra_eq_equiv {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) (k : Fin 6) :
    stepIntra x k = stepIntraEquiv L1 L2 L3 k x := by
  fin_cases k <;> rfl

/-- Lattice shifts `x' - x` in `(a₁, a₂, a₃)` coordinates for the 4 `T`-interface contacts:
* `0`: `(0,0,0)`        → `(0, 0, 0)`
* `1`: `(-1,-1,0)=-a₁`  → `(-1, 0, 0)`
* `2`: `(-1,0,-1)=-a₂`  → `(0, -1, 0)`
* `3`: `(0,-1,-1)=-a₃`  → `(0, 0, -1)` -/
def stepInterT {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) :
    Fin 4 → (ZMod L1 × ZMod L2 × ZMod L3)
  | 0 => x
  | 1 => (x.1 - 1, x.2.1, x.2.2)
  | 2 => (x.1, x.2.1 - 1, x.2.2)
  | 3 => (x.1, x.2.1, x.2.2 - 1)

def stepInterTEquiv (L1 L2 L3 : ℕ) (ℓ : Fin 4) :
    (ZMod L1 × ZMod L2 × ZMod L3) ≃ (ZMod L1 × ZMod L2 × ZMod L3) :=
  match ℓ with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun x => (x.1 - 1, x.2.1, x.2.2)
      invFun := fun x => (x.1 + 1, x.2.1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 2 =>
    { toFun := fun x => (x.1, x.2.1 - 1, x.2.2)
      invFun := fun x => (x.1, x.2.1 + 1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 3 =>
    { toFun := fun x => (x.1, x.2.1, x.2.2 - 1)
      invFun := fun x => (x.1, x.2.1, x.2.2 + 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

lemma stepInterT_eq_equiv {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) (ℓ : Fin 4) :
    stepInterT x ℓ = stepInterTEquiv L1 L2 L3 ℓ x := by
  fin_cases ℓ <;> rfl

/-- Lattice shifts `x' - x` in `(a₁, a₂, a₃)` coordinates for the 6 `O`-interface contacts:
Recall `a₁=(1,1,0), a₂=(1,0,1), a₃=(0,1,1)`:
* `0`: `(0,0,0)`             → `(0, 0, 0)`
* `1`: `(-2,0,0)=-a₁-a₂+a₃`  → `(-1, -1, +1)`
* `2`: `(-1,1,0)=-a₂+a₃`     → `(0, -1, +1)`
* `3`: `(-1,-1,0)=-a₁`       → `(-1, 0, 0)`
* `4`: `(-1,0,1)=-a₁+a₃`     → `(-1, 0, +1)`
* `5`: `(-1,0,-1)=-a₂`       → `(0, -1, 0)` -/
def stepInterO {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) :
    Fin 6 → (ZMod L1 × ZMod L2 × ZMod L3)
  | 0 => x
  | 1 => (x.1 - 1, x.2.1 - 1, x.2.2 + 1)
  | 2 => (x.1, x.2.1 - 1, x.2.2 + 1)
  | 3 => (x.1 - 1, x.2.1, x.2.2)
  | 4 => (x.1 - 1, x.2.1, x.2.2 + 1)
  | 5 => (x.1, x.2.1 - 1, x.2.2)

def stepInterOEquiv (L1 L2 L3 : ℕ) (ℓ : Fin 6) :
    (ZMod L1 × ZMod L2 × ZMod L3) ≃ (ZMod L1 × ZMod L2 × ZMod L3) :=
  match ℓ with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun x => (x.1 - 1, x.2.1 - 1, x.2.2 + 1)
      invFun := fun x => (x.1 + 1, x.2.1 + 1, x.2.2 - 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 2 =>
    { toFun := fun x => (x.1, x.2.1 - 1, x.2.2 + 1)
      invFun := fun x => (x.1, x.2.1 + 1, x.2.2 - 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 3 =>
    { toFun := fun x => (x.1 - 1, x.2.1, x.2.2)
      invFun := fun x => (x.1 + 1, x.2.1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 4 =>
    { toFun := fun x => (x.1 - 1, x.2.1, x.2.2 + 1)
      invFun := fun x => (x.1 + 1, x.2.1, x.2.2 - 1)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }
  | 5 =>
    { toFun := fun x => (x.1, x.2.1 - 1, x.2.2)
      invFun := fun x => (x.1, x.2.1 + 1, x.2.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

lemma stepInterO_eq_equiv {L1 L2 L3 : ℕ} (x : ZMod L1 × ZMod L2 × ZMod L3) (ℓ : Fin 6) :
    stepInterO x ℓ = stepInterOEquiv L1 L2 L3 ℓ x := by
  fin_cases ℓ <;> rfl

/-- Cyclic successor on `Fin M` (`M ≥ 1`). -/
def nextLayer {M : ℕ} [NeZero M] (n : Fin M) : Fin M :=
  ⟨(n.val + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩

def nextLayerEquiv (M : ℕ) [NeZero M] : Fin M ≃ Fin M where
  toFun n := ⟨(n.val + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  invFun n := ⟨(n.val + M - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  left_inv n := by
    ext; dsimp
    have hM : 0 < M := NeZero.pos M
    have hn : n.val < M := n.isLt
    by_cases hlast : n.val + 1 = M
    · rw [hlast, Nat.mod_self, zero_add]
      have : M - 1 < M := by omega
      rw [Nat.mod_eq_of_lt this]
      omega
    · have hlt : n.val + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : n.val + 1 + M - 1 = n.val + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
  right_inv n := by
    ext; dsimp
    have hM : 0 < M := NeZero.pos M
    have hn : n.val < M := n.isLt
    by_cases hzero : n.val = 0
    · rw [hzero, zero_add]
      have hlt : M - 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : M - 1 + 1 = M := by omega
      rw [this, Nat.mod_self]
    · have : n.val + M - 1 = (n.val - 1) + M := by omega
      rw [this, Nat.add_mod_right]
      have hlt : n.val - 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : n.val - 1 + 1 = n.val := by omega
      rw [this, Nat.mod_eq_of_lt hn]

/-- First-order contact extension `vᵀ E v + v · (u_q - u_p)` along a contact vector `v` from `p` to `q`. -/
def contactExt (E : Sym4) (v : Vec4) (up uq : Vec4) : ℝ :=
  Sym4.quad E v + dot4 v (sub4 uq up)

/-- Predicate stating that `(E, u)` is a feasible first-order unjamming motion of the periodic
supercell `(M, L₁, L₂, L₃)` with periodic layer pattern `ξ : Fin M → LayerType`. -/
structure FeasibleSupercellFlex (M L1 L2 L3 : ℕ) [NeZero M] [NeZero L1] [NeZero L2] [NeZero L3]
    (ξ : Fin M → LayerType) (E : Sym4) (u : SuperCell M L1 L2 L3 → Vec4) : Prop where
  vol_noninc : E.trace ≤ 0
  intra_nonneg : ∀ (n : Fin M) (x : ZMod L1 × ZMod L2 × ZMod L3) (k : Fin 6),
    0 ≤ contactExt E (intraContacts k) (u (n, x)) (u (n, stepIntra x k))
  inter_nonneg : ∀ (n : Fin M) (x : ZMod L1 × ZMod L2 × ZMod L3),
    match ξ n with
    | .T => ∀ ℓ : Fin 4,
        0 ≤ contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))
    | .O => ∀ ℓ : Fin 6,
        0 ≤ contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ))

end FiniteAffineJamming
