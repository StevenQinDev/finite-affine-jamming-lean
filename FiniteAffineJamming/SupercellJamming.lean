-- Modified by StevenQinDev from Quinn Halstead's 4D T/O formalization.
import FiniteAffineJamming.Rigidity

/-!
# Arbitrary-Supercell Strict Jamming Theorem (Zero-Fourier Elementary Proof)

This module completes **Theorem 3B (`consistent_supercell_strict_jamming`)**:
For ANY stacking period `M ≥ 1`, ANY horizontal supercell `(L₁, L₂, L₃)` (`Lᵢ ≥ 1`), and ANY
periodic T/O pattern `ξ : Fin M → LayerType`, every feasible first-order supercell flex `(E, u)`
satisfies:
1. `E = Sym4.zero` (zero macroscopic strain, neither compression nor shear);
2. `∀ p q, u p = u q` (all spheres undergo an identical uniform translation).

Notably, we prove horizontal rigidity on arbitrary `ZMod L₁ × ZMod L₂ × ZMod L₃` supercells via
an elementary **separation-of-variables + finite telescoping sum** argument on `g₁ = u₁ + u₂`,
`g₂ = u₁ + u₃`, `g₃ = u₂ + u₃`, completely avoiding complex Discrete Fourier Transforms!
-/

noncomputable section

namespace FiniteAffineJamming

/-- Telescoping sum lemma over `ZMod L`: `∑ x : ZMod L, (φ (x + 1) - φ x) = 0`. -/
lemma sum_zmod_add_one_sub {L : ℕ} [NeZero L] (φ : ZMod L → ℝ) :
    (Finset.univ : Finset (ZMod L)).sum (fun x => φ (x + 1) - φ x) = 0 := by
  rw [Finset.sum_sub_distrib]
  let e : ZMod L ≃ ZMod L :=
    { toFun := fun x => x + 1
      invFun := fun x => x - 1
      left_inv := fun x => by ring
      right_inv := fun x => by ring }
  have hshift : (Finset.univ : Finset (ZMod L)).sum (fun x => e x |> φ) =
      (Finset.univ : Finset (ZMod L)).sum (fun x => φ x) :=
    Equiv.sum_comp e φ
  dsimp [e] at hshift
  linarith

/-- Telescoping sum along an arbitrary equivalence `e : α ≃ α` on a `Fintype`:
`∑ x, (f (e x) - f x) = 0`. -/
lemma sum_equiv_sub {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ) :
    (Finset.univ : Finset α).sum (fun x => f (e x) - f x) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp e f, sub_self]

/-- In `ZMod L`, if `φ (x + 1) = φ x` for all `x`, then `φ x = φ 0` for all `x`. -/
lemma zmod_const_of_step_eq {L : ℕ} [NeZero L] {φ : ZMod L → ℝ}
    (hstep : ∀ x : ZMod L, φ (x + 1) = φ x) (x : ZMod L) : φ x = φ 0 := by
  have hnat : ∀ n : ℕ, φ (n : ZMod L) = φ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [hstep, ih]
  rw [← ZMod.natCast_zmod_val x]
  exact hnat x.val

/--Similarly, if `φ (x - 1) = φ x` for all `x`, then `φ x = φ 0`. -/
lemma zmod_const_of_pred_eq {L : ℕ} [NeZero L] {φ : ZMod L → ℝ}
    (hstep : ∀ x : ZMod L, φ (x - 1) = φ x) (x : ZMod L) : φ x = φ 0 := by
  apply zmod_const_of_step_eq (fun y => ?_) x
  have h := hstep (y + 1)
  have hid : (y + 1) - 1 = y := by ring
  rw [hid] at h
  exact h.symm

/-- On `Fin M`, if `ψ (nextLayer n) = ψ n` for all `n`, then `ψ n = ψ ⟨0, _⟩` for all `n`. -/
lemma fin_const_of_nextLayer_eq {M : ℕ} [NeZero M] {ψ : Fin M → ℝ}
    (hstep : ∀ n : Fin M, ψ (nextLayer n) = ψ n) (n : Fin M) :
    ψ n = ψ ⟨0, NeZero.pos M⟩ := by
  obtain ⟨k, hk⟩ := n
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < M := Nat.lt_of_succ_lt hk
    have hnext : nextLayer (⟨m, hm_lt⟩ : Fin M) = ⟨m + 1, hk⟩ := by
      unfold nextLayer
      ext; dsimp
      exact Nat.mod_eq_of_lt hk
    rw [← hnext, hstep]
    exact ih hm_lt

/-- Sum of `contactExt E v (u x) (u (e x))` over a finite horizontal torus cancels all displacement
terms `u` and leaves `(L₁ * L₂ * L₃) * Sym4.quad E v`. -/
lemma sum_intra_contactExt {L1 L2 L3 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3]
    (E : Sym4) (k : Fin 6) (u : (ZMod L1 × ZMod L2 × ZMod L3) → Vec4) :
    (Finset.univ : Finset (ZMod L1 × ZMod L2 × ZMod L3)).sum
      (fun x => contactExt E (intraContacts k) (u x) (u (stepIntra x k)))
    = ((Fintype.card (ZMod L1 × ZMod L2 × ZMod L3) : ℕ) : ℝ) * Sym4.quad E (intraContacts k) := by
  let v := intraContacts k
  let e := stepIntraEquiv L1 L2 L3 k
  let f : (ZMod L1 × ZMod L2 × ZMod L3) → ℝ := fun x => dot4 v (u x)
  have hterm : ∀ x, contactExt E v (u x) (u (stepIntra x k)) =
      Sym4.quad E v + (f (e x) - f x) := by
    intro x
    rw [stepIntra_eq_equiv]
    change contactExt E v (u x) (u (e x)) = Sym4.quad E v + (f (e x) - f x)
    dsimp [f]
    unfold contactExt dot4 sub4
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_add_distrib, sum_equiv_sub e f, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Sum of inter-layer contact extensions over the entire 4D supercell `Fin M × (ZMod L₁ × ZMod L₂ × ZMod L₃)`, weighted
by `stressWeight (ξ n)`: all particle displacements `u` telescope to zero across layers and
horizontal bijections. -/
lemma weighted_sum_inter_contactExt {M L1 L2 L3 : ℕ} [NeZero M] [NeZero L1] [NeZero L2] [NeZero L3]
    (ξ : Fin M → LayerType) (E : Sym4) (u : SuperCell M L1 L2 L3 → Vec4) :
    (Finset.univ : Finset (Fin M)).sum (fun n =>
      stressWeight (ξ n) * match ξ n with
      | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ =>
          (Finset.univ : Finset (ZMod L1 × ZMod L2 × ZMod L3)).sum (fun x =>
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))))
      | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ =>
          (Finset.univ : Finset (ZMod L1 × ZMod L2 × ZMod L3)).sum (fun x =>
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ)))))
    = ((Fintype.card (ZMod L1 × ZMod L2 × ZMod L3) : ℕ) : ℝ) *
      (Finset.univ : Finset (Fin M)).sum (fun n =>
        stressWeight (ξ n) * match ξ n with
        | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ => Sym4.quad E (interContactsT ℓ))
        | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ => Sym4.quad E (interContactsO ℓ))) := by
  let Torus := ZMod L1 × ZMod L2 × ZMod L3
  let W : Fin M → ℝ := fun n => (Finset.univ : Finset Torus).sum (fun x => (u (n, x)).2.2.2)
  -- For fixed layer `n`, horizontal dot products cancel because `∑_ℓ r_ℓ = 0`, leaving vertical `W (nextLayer n) - W n`.
  have hlayer : ∀ n : Fin M,
      (stressWeight (ξ n) * match ξ n with
      | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ =>
          (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))))
      | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ =>
          (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ)))))
      = ((Fintype.card Torus : ℕ) : ℝ) * (stressWeight (ξ n) * match ξ n with
          | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ => Sym4.quad E (interContactsT ℓ))
          | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ => Sym4.quad E (interContactsO ℓ)))
        + (W (nextLayer n) - W n) := by
    intro n
    have hhT_ne : layerHeight .T ≠ 0 := ne_of_gt (layerHeight_pos .T)
    have hhO_ne : layerHeight .O ≠ 0 := ne_of_gt (layerHeight_pos .O)
    cases hxn : ξ n with
    | T =>
      simp only []
      have h_each_ℓ : ∀ ℓ : Fin 4,
          (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ)))
          = ((Fintype.card Torus : ℕ) : ℝ) * Sym4.quad E (interContactsT ℓ) +
            (Finset.univ : Finset Torus).sum (fun x =>
              dot4 (interContactsT ℓ) (u (nextLayer n, x)) - dot4 (interContactsT ℓ) (u (n, x))) := by
        intro ℓ
        have hlin : ∀ x : Torus,
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))
            = Sym4.quad E (interContactsT ℓ) +
              dot4 (interContactsT ℓ) (u (nextLayer n, stepInterTEquiv L1 L2 L3 ℓ x)) -
              dot4 (interContactsT ℓ) (u (n, x)) := by
          intro x
          rw [← stepInterT_eq_equiv]
          unfold contactExt dot4 sub4
          ring
        simp_rw [hlin, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hbij := Equiv.sum_comp (stepInterTEquiv L1 L2 L3 ℓ)
          (fun y => dot4 (interContactsT ℓ) (u (nextLayer n, y)))
        rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [h_each_ℓ, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum4 : ∀ x : Torus,
          (Finset.univ : Finset (Fin 4)).sum (fun ℓ =>
            dot4 (interContactsT ℓ) (u (nextLayer n, x)) - dot4 (interContactsT ℓ) (u (n, x)))
          = 4 * layerHeight .T * ((u (nextLayer n, x)).2.2.2 - (u (n, x)).2.2.2) := by
        intro x
        rw [Fin.sum_univ_four]
        unfold dot4 interContactsT
        ring
      simp_rw [hsum4, ← Finset.mul_sum, Finset.sum_sub_distrib]
      unfold stressWeight
      dsimp [W]
      field_simp [hhT_ne]
    | O =>
      simp only []
      have h_each_ℓ : ∀ ℓ : Fin 6,
          (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ)))
          = ((Fintype.card Torus : ℕ) : ℝ) * Sym4.quad E (interContactsO ℓ) +
            (Finset.univ : Finset Torus).sum (fun x =>
              dot4 (interContactsO ℓ) (u (nextLayer n, x)) - dot4 (interContactsO ℓ) (u (n, x))) := by
        intro ℓ
        have hlin : ∀ x : Torus,
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ))
            = Sym4.quad E (interContactsO ℓ) +
              dot4 (interContactsO ℓ) (u (nextLayer n, stepInterOEquiv L1 L2 L3 ℓ x)) -
              dot4 (interContactsO ℓ) (u (n, x)) := by
          intro x
          rw [← stepInterO_eq_equiv]
          unfold contactExt dot4 sub4
          ring
        simp_rw [hlin, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hbij := Equiv.sum_comp (stepInterOEquiv L1 L2 L3 ℓ)
          (fun y => dot4 (interContactsO ℓ) (u (nextLayer n, y)))
        rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [h_each_ℓ, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum6 : ∀ x : Torus,
          (Finset.univ : Finset (Fin 6)).sum (fun ℓ =>
            dot4 (interContactsO ℓ) (u (nextLayer n, x)) - dot4 (interContactsO ℓ) (u (n, x)))
          = 6 * layerHeight .O * ((u (nextLayer n, x)).2.2.2 - (u (n, x)).2.2.2) := by
        intro x
        rw [Fin.sum_univ_six]
        unfold dot4 interContactsO
        ring
      simp_rw [hsum6, ← Finset.mul_sum, Finset.sum_sub_distrib]
      unfold stressWeight
      dsimp [W]
      field_simp [hhO_ne]
  rw [Finset.sum_congr rfl (fun n _ => hlayer n)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnext_eq : ∀ n : Fin M, nextLayer n = nextLayerEquiv M n := fun _ => rfl
  simp_rw [hnext_eq]
  rw [sum_equiv_sub (nextLayerEquiv M) W, add_zero]

/-- Helper lemma: if `f x ≥ 0` on a Finset `s` and `s.sum f = 0`, then `∀ x ∈ s, f x = 0`. -/
lemma eq_zero_of_sum_eq_zero {α : Type*} (s : Finset α) {f : α → ℝ}
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hsum : s.sum f = 0) : ∀ x ∈ s, f x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum

/-- **Zero-Fourier Horizontal Rigidity on Arbitrary 3D Torus `ZMod L₁ × ZMod L₂ × ZMod L₃`**:
If `dot4 (intraContacts k) (sub4 (u (stepIntra x k)) (u x)) = 0` for all `x` and all `k : Fin 6`,
then the horizontal components `(u x).1, (u x).2.1, (u x).2.2.1` are constant across the entire torus. -/
theorem horizontal_const_of_intra_zero {L1 L2 L3 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3]
    {u : (ZMod L1 × ZMod L2 × ZMod L3) → Vec4}
    (h : ∀ (x : ZMod L1 × ZMod L2 × ZMod L3) (k : Fin 6),
      dot4 (intraContacts k) (sub4 (u (stepIntra x k)) (u x)) = 0) :
    ∀ x : ZMod L1 × ZMod L2 × ZMod L3,
      (u x).1 = (u (0, 0, 0)).1 ∧
      (u x).2.1 = (u (0, 0, 0)).2.1 ∧
      (u x).2.2.1 = (u (0, 0, 0)).2.2.1 := by
  let g1 : ZMod L1 → ZMod L2 → ZMod L3 → ℝ := fun i1 i2 i3 => (u (i1, i2, i3)).1 + (u (i1, i2, i3)).2.1
  let g2 : ZMod L1 → ZMod L2 → ZMod L3 → ℝ := fun i1 i2 i3 => (u (i1, i2, i3)).1 + (u (i1, i2, i3)).2.2.1
  let g3 : ZMod L1 → ZMod L2 → ZMod L3 → ℝ := fun i1 i2 i3 => (u (i1, i2, i3)).2.1 + (u (i1, i2, i3)).2.2.1
  have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  -- Extract the 6 rational linear step equations
  have eq0 : ∀ i1 i2 i3, g1 (i1 + 1) i2 i3 = g1 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 0
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    dsimp [g1]; linarith
  have eq2 : ∀ i1 i2 i3, g2 i1 (i2 + 1) i3 = g2 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 2
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    dsimp [g2]; linarith
  have eq4 : ∀ i1 i2 i3, g3 i1 i2 (i3 + 1) = g3 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 4
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    dsimp [g3]; linarith
  have eq5 : ∀ i1 i2 i3, g1 (i1 + 1) (i2 - 1) i3 - g2 (i1 + 1) (i2 - 1) i3 = g1 i1 i2 i3 - g2 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 5
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    simp only [zero_mul, add_zero, zero_add] at hk
    dsimp [g1, g2]; linarith
  have eq3 : ∀ i1 i2 i3, g1 (i1 + 1) i2 (i3 - 1) - g3 (i1 + 1) i2 (i3 - 1) = g1 i1 i2 i3 - g3 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 3
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    dsimp [g1, g3]; linarith
  have eq1 : ∀ i1 i2 i3, g2 i1 (i2 + 1) (i3 - 1) - g3 i1 (i2 + 1) (i3 - 1) = g2 i1 i2 i3 - g3 i1 i2 i3 := by
    intro i1 i2 i3
    have hk := h (i1, i2, i3) 1
    unfold dot4 sub4 intraContacts stepIntra at hk
    field_simp [hne2] at hk
    dsimp [g2, g3]; linarith
  -- Separation of variables + ZMod telescoping sum.
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (NeZero.pos L1)
  have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by exact_mod_cast (NeZero.pos L2)
  -- (1) From eq5: g1(i1, i2-1, i3) - g1(i1, i2, i3) = g2(i1+1, i2, i3) - g2(i1, i2, i3)
  have hsep5 : ∀ i1 i2 i3, g1 i1 (i2 - 1) i3 - g1 i1 i2 i3 = g2 (i1 + 1) i2 i3 - g2 i1 i2 i3 := by
    intro i1 i2 i3
    have h_g1 : g1 (i1 + 1) (i2 - 1) i3 = g1 i1 (i2 - 1) i3 := eq0 i1 (i2 - 1) i3
    have h_g2 : g2 (i1 + 1) (i2 - 1) i3 = g2 (i1 + 1) i2 i3 := by
      have := eq2 (i1 + 1) (i2 - 1) i3
      have hid : (i2 - 1) + 1 = i2 := by ring
      rw [hid] at this; exact this.symm
    have h5 := eq5 i1 i2 i3
    linarith
  have hg1_step2 : ∀ i1 i2 i3, g1 i1 (i2 - 1) i3 = g1 i1 i2 i3 := by
    intro i1 i2 i3
    let c := g1 0 (i2 - 1) i3 - g1 0 i2 i3
    have hc_indep : ∀ j1 : ZMod L1, g2 (j1 + 1) i2 i3 - g2 j1 i2 i3 = c := by
      intro j1
      rw [← hsep5 j1 i2 i3]
      have h1 := zmod_const_of_step_eq (φ := fun z => g1 z (i2 - 1) i3) (fun z => eq0 z (i2 - 1) i3) j1
      have h2 := zmod_const_of_step_eq (φ := fun z => g1 z i2 i3) (fun z => eq0 z i2 i3) j1
      dsimp [c]; linarith
    have hsum0 := sum_zmod_add_one_sub (fun j1 : ZMod L1 => g2 j1 i2 i3)
    simp_rw [hc_indep] at hsum0
    rw [Finset.sum_const, Finset.card_univ, ZMod.card] at hsum0
    have hc0 : c = 0 := by
      simp only [nsmul_eq_mul] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hL1_pos)
    have hcur : g1 i1 (i2 - 1) i3 - g1 i1 i2 i3 = c := by
      dsimp [c]
      have h1 := zmod_const_of_step_eq (φ := fun z => g1 z (i2 - 1) i3) (fun z => eq0 z (i2 - 1) i3) i1
      have h2 := zmod_const_of_step_eq (φ := fun z => g1 z i2 i3) (fun z => eq0 z i2 i3) i1
      linarith
    linarith
  have hg2_step1 : ∀ i1 i2 i3, g2 (i1 + 1) i2 i3 = g2 i1 i2 i3 := by
    intro i1 i2 i3
    have hs := hsep5 i1 i2 i3
    have hg := hg1_step2 i1 i2 i3
    linarith
  -- (2) From eq3: g1(i1, i2, i3-1) - g1(i1, i2, i3) = g3(i1+1, i2, i3) - g3(i1, i2, i3)
  have hsep3 : ∀ i1 i2 i3, g1 i1 i2 (i3 - 1) - g1 i1 i2 i3 = g3 (i1 + 1) i2 i3 - g3 i1 i2 i3 := by
    intro i1 i2 i3
    have h_g1 : g1 (i1 + 1) i2 (i3 - 1) = g1 i1 i2 (i3 - 1) := eq0 i1 i2 (i3 - 1)
    have h_g3 : g3 (i1 + 1) i2 (i3 - 1) = g3 (i1 + 1) i2 i3 := by
      have := eq4 (i1 + 1) i2 (i3 - 1)
      have hid : (i3 - 1) + 1 = i3 := by ring
      rw [hid] at this; exact this.symm
    have h3 := eq3 i1 i2 i3
    linarith
  have hg1_step3 : ∀ i1 i2 i3, g1 i1 i2 (i3 - 1) = g1 i1 i2 i3 := by
    intro i1 i2 i3
    let c := g1 0 i2 (i3 - 1) - g1 0 i2 i3
    have hc_indep : ∀ j1 : ZMod L1, g3 (j1 + 1) i2 i3 - g3 j1 i2 i3 = c := by
      intro j1
      rw [← hsep3 j1 i2 i3]
      have h1 := zmod_const_of_step_eq (φ := fun z => g1 z i2 (i3 - 1)) (fun z => eq0 z i2 (i3 - 1)) j1
      have h2 := zmod_const_of_step_eq (φ := fun z => g1 z i2 i3) (fun z => eq0 z i2 i3) j1
      dsimp [c]; linarith
    have hsum0 := sum_zmod_add_one_sub (fun j1 : ZMod L1 => g3 j1 i2 i3)
    simp_rw [hc_indep] at hsum0
    rw [Finset.sum_const, Finset.card_univ, ZMod.card] at hsum0
    have hc0 : c = 0 := by
      simp only [nsmul_eq_mul] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hL1_pos)
    have hcur : g1 i1 i2 (i3 - 1) - g1 i1 i2 i3 = c := by
      dsimp [c]
      have h1 := zmod_const_of_step_eq (φ := fun z => g1 z i2 (i3 - 1)) (fun z => eq0 z i2 (i3 - 1)) i1
      have h2 := zmod_const_of_step_eq (φ := fun z => g1 z i2 i3) (fun z => eq0 z i2 i3) i1
      linarith
    linarith
  have hg3_step1 : ∀ i1 i2 i3, g3 (i1 + 1) i2 i3 = g3 i1 i2 i3 := by
    intro i1 i2 i3
    have hs := hsep3 i1 i2 i3
    have hg := hg1_step3 i1 i2 i3
    linarith
  -- (3) From eq1: g2(i1, i2, i3-1) - g2(i1, i2, i3) = g3(i1, i2+1, i3) - g3(i1, i2, i3)
  have hsep1 : ∀ i1 i2 i3, g2 i1 i2 (i3 - 1) - g2 i1 i2 i3 = g3 i1 (i2 + 1) i3 - g3 i1 i2 i3 := by
    intro i1 i2 i3
    have h_g2 : g2 i1 (i2 + 1) (i3 - 1) = g2 i1 i2 (i3 - 1) := eq2 i1 i2 (i3 - 1)
    have h_g3 : g3 i1 (i2 + 1) (i3 - 1) = g3 i1 (i2 + 1) i3 := by
      have := eq4 i1 (i2 + 1) (i3 - 1)
      have hid : (i3 - 1) + 1 = i3 := by ring
      rw [hid] at this; exact this.symm
    have h1 := eq1 i1 i2 i3
    linarith
  have hg2_step3 : ∀ i1 i2 i3, g2 i1 i2 (i3 - 1) = g2 i1 i2 i3 := by
    intro i1 i2 i3
    let c := g2 i1 0 (i3 - 1) - g2 i1 0 i3
    have hc_indep : ∀ j2 : ZMod L2, g3 i1 (j2 + 1) i3 - g3 i1 j2 i3 = c := by
      intro j2
      rw [← hsep1 i1 j2 i3]
      have h1 := zmod_const_of_step_eq (φ := fun z => g2 i1 z (i3 - 1)) (fun z => eq2 i1 z (i3 - 1)) j2
      have h2 := zmod_const_of_step_eq (φ := fun z => g2 i1 z i3) (fun z => eq2 i1 z i3) j2
      dsimp [c]; linarith
    have hsum0 := sum_zmod_add_one_sub (fun j2 : ZMod L2 => g3 i1 j2 i3)
    simp_rw [hc_indep] at hsum0
    rw [Finset.sum_const, Finset.card_univ, ZMod.card] at hsum0
    have hc0 : c = 0 := by
      simp only [nsmul_eq_mul] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hL2_pos)
    have hcur : g2 i1 i2 (i3 - 1) - g2 i1 i2 i3 = c := by
      dsimp [c]
      have h1 := zmod_const_of_step_eq (φ := fun z => g2 i1 z (i3 - 1)) (fun z => eq2 i1 z (i3 - 1)) i2
      have h2 := zmod_const_of_step_eq (φ := fun z => g2 i1 z i3) (fun z => eq2 i1 z i3) i2
      linarith
    linarith
  have hg3_step2 : ∀ i1 i2 i3, g3 i1 (i2 + 1) i3 = g3 i1 i2 i3 := by
    intro i1 i2 i3
    have hs := hsep1 i1 i2 i3
    have hg := hg2_step3 i1 i2 i3
    linarith
  -- Now g1, g2, g3 are constant in all 3 coordinates.
  have hg1_const : ∀ i1 i2 i3, g1 i1 i2 i3 = g1 0 0 0 := by
    intro i1 i2 i3
    calc g1 i1 i2 i3 = g1 0 i2 i3 := zmod_const_of_step_eq (φ := fun z => g1 z i2 i3) (fun z => eq0 z i2 i3) i1
      _ = g1 0 0 i3 := zmod_const_of_pred_eq (φ := fun z => g1 0 z i3) (fun z => hg1_step2 0 z i3) i2
      _ = g1 0 0 0 := zmod_const_of_pred_eq (φ := fun z => g1 0 0 z) (fun z => hg1_step3 0 0 z) i3
  have hg2_const : ∀ i1 i2 i3, g2 i1 i2 i3 = g2 0 0 0 := by
    intro i1 i2 i3
    calc g2 i1 i2 i3 = g2 0 i2 i3 := zmod_const_of_step_eq (φ := fun z => g2 z i2 i3) (fun z => hg2_step1 z i2 i3) i1
      _ = g2 0 0 i3 := zmod_const_of_step_eq (φ := fun z => g2 0 z i3) (fun z => eq2 0 z i3) i2
      _ = g2 0 0 0 := zmod_const_of_pred_eq (φ := fun z => g2 0 0 z) (fun z => hg2_step3 0 0 z) i3
  have hg3_const : ∀ i1 i2 i3, g3 i1 i2 i3 = g3 0 0 0 := by
    intro i1 i2 i3
    calc g3 i1 i2 i3 = g3 0 i2 i3 := zmod_const_of_step_eq (φ := fun z => g3 z i2 i3) (fun z => hg3_step1 z i2 i3) i1
      _ = g3 0 0 i3 := zmod_const_of_step_eq (φ := fun z => g3 0 z i3) (fun z => hg3_step2 0 z i3) i2
      _ = g3 0 0 0 := zmod_const_of_step_eq (φ := fun z => g3 0 0 z) (fun z => eq4 0 0 z) i3
  intro ⟨i1, i2, i3⟩
  have c1 := hg1_const i1 i2 i3
  have c2 := hg2_const i1 i2 i3
  have c3 := hg3_const i1 i2 i3
  dsimp [g1, g2, g3] at c1 c2 c3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Main Theorem 3B (Consistent First-Order Strict Jamming Across All Supercells)**:
For ANY vertical period `M ≥ 1`, ANY horizontal supercell `(L₁, L₂, L₃)` (`Lᵢ ≥ 1`), and ANY
periodic stacking pattern `ξ : Fin M → LayerType`, every feasible first-order unjamming motion
`(E, u)` has `E = Sym4.zero` and `u` identically constant across all spheres in the supercell. -/
theorem consistent_supercell_strict_jamming (M L1 L2 L3 : ℕ)
    [NeZero M] [NeZero L1] [NeZero L2] [NeZero L3]
    (ξ : Fin M → LayerType) (E : Sym4) (u : SuperCell M L1 L2 L3 → Vec4)
    (hflex : FeasibleSupercellFlex M L1 L2 L3 ξ E u) :
    E = Sym4.zero ∧ ∀ p : SuperCell M L1 L2 L3, u p = u (⟨0, NeZero.pos M⟩, (0, 0, 0)) := by
  let Torus := ZMod L1 × ZMod L2 × ZMod L3
  let N_torus : ℝ := ((Fintype.card Torus : ℕ) : ℝ)
  have hN_pos : 0 < N_torus := by
    dsimp [N_torus]
    exact_mod_cast Fintype.card_pos (α := Torus)
  -- Step 1: Combine weighted intra-layer + inter-layer contact extensions using our isotropic self-stress.
  let intraSum (n : Fin M) : ℝ :=
    (Finset.univ : Finset (Fin 6)).sum (fun k =>
      (Finset.univ : Finset Torus).sum (fun x =>
        contactExt E (intraContacts k) (u (n, x)) (u (n, stepIntra x k))))
  let interSum (n : Fin M) : ℝ :=
    match ξ n with
    | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ =>
        (Finset.univ : Finset Torus).sum (fun x =>
          contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))))
    | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ =>
        (Finset.univ : Finset Torus).sum (fun x =>
          contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ))))
  have hintra_eval : ∀ n : Fin M, intraSum n =
      N_torus * (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k)) := by
    intro n
    dsimp [intraSum, N_torus]
    rw [Finset.sum_congr rfl (fun k _ => sum_intra_contactExt E k (fun x => u (n, x))), ← Finset.mul_sum]
  have htotal_id :
      (Finset.univ : Finset (Fin M)).sum (fun n => stressWeight (ξ n) * (intraSum n + interSum n))
      = N_torus * ((Finset.univ : Finset (Fin M)).sum (fun n => layerHeight (ξ n))) * E.trace := by
    simp_rw [mul_add, Finset.sum_add_distrib, hintra_eval]
    dsimp [interSum]
    rw [weighted_sum_inter_contactExt]
    have hfactor : ∀ n : Fin M,
        stressWeight (ξ n) * (N_torus * (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k))) =
        N_torus * (stressWeight (ξ n) * (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k))) :=
      fun _ => by ring
    rw [Finset.sum_congr rfl (fun n _ => hfactor n), ← Finset.mul_sum]
    dsimp [N_torus]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hiso : ∀ n : Fin M,
        stressWeight (ξ n) * (Finset.univ : Finset (Fin 6)).sum (fun k => Sym4.quad E (intraContacts k)) +
        (stressWeight (ξ n) * match ξ n with
          | .T => (Finset.univ : Finset (Fin 4)).sum (fun ℓ => Sym4.quad E (interContactsT ℓ))
          | .O => (Finset.univ : Finset (Fin 6)).sum (fun ℓ => Sym4.quad E (interContactsO ℓ)))
        = layerHeight (ξ n) * E.trace := by
      intro n
      cases hxn : ξ n
      · simpa [← mul_add] using stress_isotropic_T E
      · simpa [← mul_add] using stress_isotropic_O E
    simp_rw [hiso, ← Finset.sum_mul]
    ring
  have H_pos : 0 < (Finset.univ : Finset (Fin M)).sum (fun n => layerHeight (ξ n)) := by
    refine Finset.sum_pos (fun n _ => layerHeight_pos (ξ n)) ?_
    exact ⟨⟨0, NeZero.pos M⟩, Finset.mem_univ _⟩
  have hterm_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ stressWeight (ξ n) * (intraSum n + interSum n) := by
    intro n _
    have hw := le_of_lt (stressWeight_pos (ξ n))
    have hi1 : 0 ≤ intraSum n := Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun x _ => hflex.intra_nonneg n x k))
    have hi2 : 0 ≤ interSum n := by
      dsimp [interSum]
      have hinter := hflex.inter_nonneg n
      cases hxn : ξ n
      · rw [hxn] at hinter
        exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun x _ => hinter x ℓ))
      · rw [hxn] at hinter
        exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun x _ => hinter x ℓ))
    exact mul_nonneg hw (add_nonneg hi1 hi2)
  have hsum_ge_zero : 0 ≤ (Finset.univ : Finset (Fin M)).sum
      (fun n => stressWeight (ξ n) * (intraSum n + interSum n)) :=
    Finset.sum_nonneg hterm_nonneg
  have hsum_le_zero : (Finset.univ : Finset (Fin M)).sum
      (fun n => stressWeight (ξ n) * (intraSum n + interSum n)) ≤ 0 := by
    rw [htotal_id]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hN_pos) (le_of_lt H_pos)) hflex.vol_noninc
  have hsum_zero : (Finset.univ : Finset (Fin M)).sum
      (fun n => stressWeight (ξ n) * (intraSum n + interSum n)) = 0 :=
    le_antisymm hsum_le_zero hsum_ge_zero
  have htrace_zero : E.trace = 0 := by
    rw [htotal_id] at hsum_zero
    have hNH : N_torus * (Finset.univ : Finset (Fin M)).sum (fun n => layerHeight (ξ n)) ≠ 0 :=
      ne_of_gt (mul_pos hN_pos H_pos)
    exact (mul_eq_zero.mp hsum_zero).resolve_left hNH
  -- Every layer sum `intraSum n = 0` and `interSum n = 0`, hence EVERY contact extension = 0.
  have hlayer_zero := eq_zero_of_sum_eq_zero Finset.univ hterm_nonneg hsum_zero
  have hintra_all_zero : ∀ (n : Fin M) (x : Torus) (k : Fin 6),
      contactExt E (intraContacts k) (u (n, x)) (u (n, stepIntra x k)) = 0 := by
    intro n x k
    have hn0 := hlayer_zero n (Finset.mem_univ n)
    have hw_ne := ne_of_gt (stressWeight_pos (ξ n))
    have hboth : intraSum n + interSum n = 0 := (mul_eq_zero.mp hn0).resolve_left hw_ne
    have hi1 : 0 ≤ intraSum n := Finset.sum_nonneg (fun k' _ =>
      Finset.sum_nonneg (fun x' _ => hflex.intra_nonneg n x' k'))
    have hi2 : 0 ≤ interSum n := by
      dsimp [interSum]; have hinter := hflex.inter_nonneg n
      cases hxn : ξ n <;> rw [hxn] at hinter <;>
        exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ))
    have hintra0 : intraSum n = 0 := by linarith
    have hk0 := eq_zero_of_sum_eq_zero Finset.univ
      (fun k' _ => Finset.sum_nonneg (fun x' _ => hflex.intra_nonneg n x' k')) hintra0 k (Finset.mem_univ k)
    exact eq_zero_of_sum_eq_zero Finset.univ (fun x' _ => hflex.intra_nonneg n x' k) hk0 x (Finset.mem_univ x)
  have hinter_sum_zero : ∀ n : Fin M, interSum n = 0 := by
    intro n
    have hn0 := hlayer_zero n (Finset.mem_univ n)
    have hw_ne := ne_of_gt (stressWeight_pos (ξ n))
    have hboth : intraSum n + interSum n = 0 := (mul_eq_zero.mp hn0).resolve_left hw_ne
    have hi1 : 0 ≤ intraSum n := Finset.sum_nonneg (fun k' _ =>
      Finset.sum_nonneg (fun x' _ => hflex.intra_nonneg n x' k'))
    have hi2 : 0 ≤ interSum n := by
      dsimp [interSum]; have hinter := hflex.inter_nonneg n
      cases hxn : ξ n <;> rw [hxn] at hinter <;>
        exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ))
    linarith
  -- Step 2: Deduce `Sym4.quad E (intraContacts k) = 0`, so the 3×3 horizontal block of E and `E.e44` vanish.
  let n0 : Fin M := ⟨0, NeZero.pos M⟩
  have hquad_intra : ∀ k : Fin 6, Sym4.quad E (intraContacts k) = 0 := by
    intro k
    have hs := sum_intra_contactExt E k (fun x => u (n0, x))
    simp_rw [hintra_all_zero n0 _ k] at hs
    rw [Finset.sum_const_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (ne_of_gt hN_pos)
  obtain ⟨he11, he22, he33, he12, he13, he23⟩ := sym3_zero_of_intraContacts_quad_zero hquad_intra
  have he44 : E.e44 = 0 := by
    unfold Sym4.trace at htrace_zero
    linarith
  -- Step 3: Each layer's horizontal displacement is constant `(U₁ n, U₂ n, U₃ n)`.
  have hhor_const : ∀ (n : Fin M) (x : Torus),
      (u (n, x)).1 = (u (n, (0, 0, 0))).1 ∧
      (u (n, x)).2.1 = (u (n, (0, 0, 0))).2.1 ∧
      (u (n, x)).2.2.1 = (u (n, (0, 0, 0))).2.2.1 := by
    intro n
    apply horizontal_const_of_intra_zero
    intro x k
    have h0 := hintra_all_zero n x k
    unfold contactExt at h0
    rw [hquad_intra k, zero_add] at h0
    exact h0
  -- Step 4: Average inter-layer equalities over `x ∈ Torus` to cancel shear `(e14, e24, e34)`.
  let U_hor : Fin M → Vec3 := fun n => ((u (n, (0, 0, 0))).1, (u (n, (0, 0, 0))).2.1, (u (n, (0, 0, 0))).2.2.1)
  have hshear_rel : ∀ n : Fin M,
      sub3 (U_hor (nextLayer n)) (U_hor n) =
        (-2 * layerHeight (ξ n) * E.e14, -2 * layerHeight (ξ n) * E.e24, -2 * layerHeight (ξ n) * E.e34) := by
    intro n
    let Wavg : Fin M → ℝ := fun m => ((Finset.univ : Finset Torus).sum (fun x => (u (m, x)).2.2.2)) / N_torus
    have hne2 : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
    have hN_ne := ne_of_gt hN_pos
    have hinter := hflex.inter_nonneg n
    have his0 := hinter_sum_zero n
    dsimp [interSum] at his0
    cases hxn : ξ n with
    | T =>
      rw [hxn] at hinter his0
      have hℓ0 : ∀ ℓ : Fin 4, ∀ x : Torus,
          contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ)) = 0 := by
        intro ℓ x
        have hs1 := eq_zero_of_sum_eq_zero Finset.univ
          (fun ℓ' _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ')) his0 ℓ (Finset.mem_univ ℓ)
        exact eq_zero_of_sum_eq_zero Finset.univ (fun x' _ => hinter x' ℓ) hs1 x (Finset.mem_univ x)
      -- Sum over `x : Torus` for each `ℓ : Fin 4`
      have havgT : ∀ ℓ : Fin 4,
          dot3 ((interContactsT ℓ).1, (interContactsT ℓ).2.1, (interContactsT ℓ).2.2.1)
            ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .T * E.e14,
              (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .T * E.e24,
              (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .T * E.e34 )
          + layerHeight .T * (Wavg (nextLayer n) - Wavg n) = 0 := by
        intro ℓ
        have hsum_x : (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ))) = 0 := by
          simp_rw [hℓ0 ℓ]; simp
        have hexp : ∀ x : Torus,
            contactExt E (interContactsT ℓ) (u (n, x)) (u (nextLayer n, stepInterT x ℓ)) =
            dot3 ((interContactsT ℓ).1, (interContactsT ℓ).2.1, (interContactsT ℓ).2.2.1)
              ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .T * E.e14,
                (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .T * E.e24,
                (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .T * E.e34 )
            + layerHeight .T * ((u (nextLayer n, stepInterTEquiv L1 L2 L3 ℓ x)).2.2.2 - (u (n, x)).2.2.2) := by
          intro x
          obtain ⟨hx1, hx2, hx3⟩ := hhor_const n x
          obtain ⟨hy1, hy2, hy3⟩ := hhor_const (nextLayer n) (stepInterT x ℓ)
          rw [← stepInterT_eq_equiv]
          unfold contactExt Sym4.quad dot4 sub4 dot3
          rw [he11, he22, he33, he44, he12, he13, he23, hx1, hx2, hx3, hy1, hy2, hy3]
          dsimp [U_hor]
          fin_cases ℓ <;> unfold interContactsT <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum_x
        rw [← Finset.mul_sum, Finset.sum_sub_distrib,
            Equiv.sum_comp (stepInterTEquiv L1 L2 L3 ℓ) (fun y => (u (nextLayer n, y)).2.2.2)] at hsum_x
        dsimp [Wavg, N_torus] at *
        simp only [nsmul_eq_mul] at hsum_x
        field_simp [hN_ne]
        linarith
      let V_T : Vec3 :=
        ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .T * E.e14,
          (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .T * E.e24,
          (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .T * E.e34 )
      have hw0 : Wavg (nextLayer n) - Wavg n = 0 := by
        have hid4 : 4 * layerHeight .T * (Wavg (nextLayer n) - Wavg n) =
            (dot3 ((interContactsT 0).1, (interContactsT 0).2.1, (interContactsT 0).2.2.1) V_T + layerHeight .T * (Wavg (nextLayer n) - Wavg n)) +
            (dot3 ((interContactsT 1).1, (interContactsT 1).2.1, (interContactsT 1).2.2.1) V_T + layerHeight .T * (Wavg (nextLayer n) - Wavg n)) +
            (dot3 ((interContactsT 2).1, (interContactsT 2).2.1, (interContactsT 2).2.2.1) V_T + layerHeight .T * (Wavg (nextLayer n) - Wavg n)) +
            (dot3 ((interContactsT 3).1, (interContactsT 3).2.1, (interContactsT 3).2.2.1) V_T + layerHeight .T * (Wavg (nextLayer n) - Wavg n)) := by
          unfold dot3 interContactsT
          have hneg : (-1 : ℝ) / (2 * Real.sqrt 2) = - (1 / (2 * Real.sqrt 2)) := by ring
          simp only [hneg]
          ring
        dsimp [V_T] at hid4
        rw [havgT 0, havgT 1, havgT 2, havgT 3] at hid4
        norm_num at hid4
        exact hid4.resolve_left (ne_of_gt (layerHeight_pos .T))
      have ha0 := havgT 0; have ha1 := havgT 1; have ha2 := havgT 2; have ha3 := havgT 3
      have hw_eq : Wavg (nextLayer n) = Wavg n := sub_eq_zero.mp hw0
      rw [hw_eq, sub_self, mul_zero, add_zero] at ha0 ha1 ha2 ha3
      unfold dot3 interContactsT at ha0 ha1 ha2 ha3
      field_simp [hne2] at ha0 ha1 ha2 ha3
      ring_nf at ha0 ha1 ha2 ha3
      unfold sub3
      ext <;> dsimp <;> linarith
    | O =>
      rw [hxn] at hinter his0
      have hℓ0 : ∀ ℓ : Fin 6, ∀ x : Torus,
          contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ)) = 0 := by
        intro ℓ x
        have hs1 := eq_zero_of_sum_eq_zero Finset.univ
          (fun ℓ' _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ')) his0 ℓ (Finset.mem_univ ℓ)
        exact eq_zero_of_sum_eq_zero Finset.univ (fun x' _ => hinter x' ℓ) hs1 x (Finset.mem_univ x)
      have havgO : ∀ ℓ : Fin 6,
          dot3 ((interContactsO ℓ).1, (interContactsO ℓ).2.1, (interContactsO ℓ).2.2.1)
            ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .O * E.e14,
              (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .O * E.e24,
              (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .O * E.e34 )
          + layerHeight .O * (Wavg (nextLayer n) - Wavg n) = 0 := by
        intro ℓ
        have hsum_x : (Finset.univ : Finset Torus).sum (fun x =>
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ))) = 0 := by
          simp_rw [hℓ0 ℓ]; simp
        have hexp : ∀ x : Torus,
            contactExt E (interContactsO ℓ) (u (n, x)) (u (nextLayer n, stepInterO x ℓ)) =
            dot3 ((interContactsO ℓ).1, (interContactsO ℓ).2.1, (interContactsO ℓ).2.2.1)
              ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .O * E.e14,
                (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .O * E.e24,
                (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .O * E.e34 )
            + layerHeight .O * ((u (nextLayer n, stepInterOEquiv L1 L2 L3 ℓ x)).2.2.2 - (u (n, x)).2.2.2) := by
          intro x
          obtain ⟨hx1, hx2, hx3⟩ := hhor_const n x
          obtain ⟨hy1, hy2, hy3⟩ := hhor_const (nextLayer n) (stepInterO x ℓ)
          rw [← stepInterO_eq_equiv]
          unfold contactExt Sym4.quad dot4 sub4 dot3
          rw [he11, he22, he33, he44, he12, he13, he23, hx1, hx2, hx3, hy1, hy2, hy3]
          dsimp [U_hor]
          fin_cases ℓ <;> unfold interContactsO <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum_x
        rw [← Finset.mul_sum, Finset.sum_sub_distrib,
            Equiv.sum_comp (stepInterOEquiv L1 L2 L3 ℓ) (fun y => (u (nextLayer n, y)).2.2.2)] at hsum_x
        dsimp [Wavg, N_torus] at *
        simp only [nsmul_eq_mul] at hsum_x
        field_simp [hN_ne]
        linarith
      let V_O : Vec3 :=
        ( (U_hor (nextLayer n)).1 - (U_hor n).1 + 2 * layerHeight .O * E.e14,
          (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 + 2 * layerHeight .O * E.e24,
          (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 + 2 * layerHeight .O * E.e34 )
      have hw0 : Wavg (nextLayer n) - Wavg n = 0 := by
        have hid2 : 2 * layerHeight .O * (Wavg (nextLayer n) - Wavg n) =
            (dot3 ((interContactsO 0).1, (interContactsO 0).2.1, (interContactsO 0).2.2.1) V_O + layerHeight .O * (Wavg (nextLayer n) - Wavg n)) +
            (dot3 ((interContactsO 1).1, (interContactsO 1).2.1, (interContactsO 1).2.2.1) V_O + layerHeight .O * (Wavg (nextLayer n) - Wavg n)) := by
          unfold dot3 interContactsO
          have hneg : (-1 : ℝ) / Real.sqrt 2 = - (1 / Real.sqrt 2) := by ring
          simp only [hneg]
          ring
        dsimp [V_O] at hid2
        rw [havgO 0, havgO 1] at hid2
        norm_num at hid2
        exact hid2.resolve_left (ne_of_gt (layerHeight_pos .O))
      have ha0 := havgO 0; have ha1 := havgO 1; have ha2 := havgO 2
      have ha3 := havgO 3; have ha4 := havgO 4; have ha5 := havgO 5
      have hw_eq : Wavg (nextLayer n) = Wavg n := sub_eq_zero.mp hw0
      rw [hw_eq, sub_self, mul_zero, add_zero] at ha0 ha1 ha2 ha3 ha4 ha5
      unfold dot3 interContactsO at ha0 ha1 ha2 ha3 ha4 ha5
      field_simp [hne2] at ha0 ha1 ha2 ha3 ha4 ha5
      ring_nf at ha0 ha1 ha2 ha3 ha4 ha5
      unfold sub3
      ext <;> dsimp <;> linarith
  -- Sum `hshear_rel n` over the periodic cycle `n ∈ Fin M` to prove `E.e14 = E.e24 = E.e34 = 0`.
  have he14 : E.e14 = 0 := by
    have htel := sum_equiv_sub (nextLayerEquiv M) (fun n => (U_hor n).1)
    have hterm : ∀ n : Fin M, (U_hor (nextLayerEquiv M n)).1 - (U_hor n).1 = -2 * layerHeight (ξ n) * E.e14 := by
      intro n
      change (U_hor (nextLayer n)).1 - (U_hor n).1 = -2 * layerHeight (ξ n) * E.e14
      have h := congrArg Prod.fst (hshear_rel n); dsimp [sub3] at h; linarith
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum] at htel
    nlinarith [H_pos]
  have he24 : E.e24 = 0 := by
    have htel := sum_equiv_sub (nextLayerEquiv M) (fun n => (U_hor n).2.1)
    have hterm : ∀ n : Fin M, (U_hor (nextLayerEquiv M n)).2.1 - (U_hor n).2.1 = -2 * layerHeight (ξ n) * E.e24 := by
      intro n
      change (U_hor (nextLayer n)).2.1 - (U_hor n).2.1 = -2 * layerHeight (ξ n) * E.e24
      have h := congrArg (fun p => p.2.1) (hshear_rel n); dsimp [sub3] at h; linarith
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum] at htel
    nlinarith [H_pos]
  have he34 : E.e34 = 0 := by
    have htel := sum_equiv_sub (nextLayerEquiv M) (fun n => (U_hor n).2.2)
    have hterm : ∀ n : Fin M, (U_hor (nextLayerEquiv M n)).2.2 - (U_hor n).2.2 = -2 * layerHeight (ξ n) * E.e34 := by
      intro n
      change (U_hor (nextLayer n)).2.2 - (U_hor n).2.2 = -2 * layerHeight (ξ n) * E.e34
      have h := congrArg (fun p => p.2.2) (hshear_rel n); dsimp [sub3] at h; linarith
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum] at htel
    nlinarith [H_pos]
  have hE_zero : E = Sym4.zero := by
    ext <;> simp [Sym4.zero, he11, he22, he33, he44, he12, he13, he14, he23, he24, he34]
  -- Step 5: Now `E = 0` and `U_hor (nextLayer n) = U_hor n`, so every single inter-layer bond
  -- directly equates the vertical displacements `(u (nextLayer n, x')).2.2.2 = (u (n, x)).2.2.2`.
  have hU_const : ∀ n : Fin M, U_hor n = U_hor n0 := by
    intro n
    have hc1 := fin_const_of_nextLayer_eq (ψ := fun m => (U_hor m).1) (fun m => by
      have hs := congrArg Prod.fst (hshear_rel m); rw [he14] at hs; dsimp [sub3] at hs; linarith) n
    have hc2 := fin_const_of_nextLayer_eq (ψ := fun m => (U_hor m).2.1) (fun m => by
      have hs := congrArg (fun p => p.2.1) (hshear_rel m); rw [he24] at hs; dsimp [sub3] at hs; linarith) n
    have hc3 := fin_const_of_nextLayer_eq (ψ := fun m => (U_hor m).2.2) (fun m => by
      have hs := congrArg (fun p => p.2.2) (hshear_rel m); rw [he34] at hs; dsimp [sub3] at hs; linarith) n
    ext <;> [exact hc1; exact hc2; exact hc3]
  -- Pointwise vertical equality along every inter-layer contact.
  have hvert_bonds : ∀ (n : Fin M) (x : Torus),
      (u (nextLayer n, x)).2.2.2 = (u (n, x)).2.2.2 ∧
      (u (nextLayer n, (x.1 - 1, x.2.1, x.2.2))).2.2.2 = (u (n, x)).2.2.2 ∧
      (u (nextLayer n, (x.1, x.2.1 - 1, x.2.2))).2.2.2 = (u (n, x)).2.2.2 ∧
      (u (nextLayer n, (x.1, x.2.1, x.2.2 - 1))).2.2.2 = (u (n, x)).2.2.2 := by
    intro n x
    have hinter := hflex.inter_nonneg n
    have his0 := hinter_sum_zero n
    dsimp [interSum] at his0
    have hhor_eq : ∀ y : Torus,
        (u (nextLayer n, y)).1 - (u (n, x)).1 = 0 ∧
        (u (nextLayer n, y)).2.1 - (u (n, x)).2.1 = 0 ∧
        (u (nextLayer n, y)).2.2.1 - (u (n, x)).2.2.1 = 0 := by
      intro y
      obtain ⟨hx1, hx2, hx3⟩ := hhor_const n x
      obtain ⟨hy1, hy2, hy3⟩ := hhor_const (nextLayer n) y
      have hUn := hU_const n
      have hUn1 := hU_const (nextLayer n)
      dsimp [U_hor] at hUn hUn1
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg Prod.fst (hUn1.trans hUn.symm); dsimp at this; linarith
      · have := congrArg (fun p => p.2.1) (hUn1.trans hUn.symm); dsimp at this; linarith
      · have := congrArg (fun p => p.2.2) (hUn1.trans hUn.symm); dsimp at this; linarith
    cases hxn : ξ n with
    | T =>
      rw [hxn] at hinter his0
      have hbond : ∀ ℓ : Fin 4, (u (nextLayer n, stepInterT x ℓ)).2.2.2 = (u (n, x)).2.2.2 := by
        intro ℓ
        have hs1 := eq_zero_of_sum_eq_zero Finset.univ
          (fun ℓ' _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ')) his0 ℓ (Finset.mem_univ ℓ)
        have hx0 := eq_zero_of_sum_eq_zero Finset.univ (fun x' _ => hinter x' ℓ) hs1 x (Finset.mem_univ x)
        rw [hE_zero] at hx0
        unfold contactExt Sym4.quad Sym4.zero dot4 sub4 at hx0
        obtain ⟨hd1, hd2, hd3⟩ := hhor_eq (stepInterT x ℓ)
        rw [hd1, hd2, hd3] at hx0
        have hv4 : (interContactsT ℓ).2.2.2 = layerHeight .T := by fin_cases ℓ <;> rfl
        rw [hv4] at hx0
        simp at hx0
        rcases hx0 with hh0 | hdiff
        · exfalso; exact (ne_of_gt (layerHeight_pos .T)) hh0
        · linarith
      exact ⟨hbond 0, hbond 1, hbond 2, hbond 3⟩
    | O =>
      rw [hxn] at hinter his0
      have hbond : ∀ (y : Torus) (ℓ : Fin 6), (u (nextLayer n, stepInterO y ℓ)).2.2.2 = (u (n, y)).2.2.2 := by
        intro y ℓ
        have hs1 := eq_zero_of_sum_eq_zero Finset.univ
          (fun ℓ' _ => Finset.sum_nonneg (fun x' _ => hinter x' ℓ')) his0 ℓ (Finset.mem_univ ℓ)
        have hx0 := eq_zero_of_sum_eq_zero Finset.univ (fun x' _ => hinter x' ℓ) hs1 y (Finset.mem_univ y)
        rw [hE_zero] at hx0
        unfold contactExt Sym4.quad Sym4.zero dot4 sub4 at hx0
        have hhor_cos_aux : (u (nextLayer n, stepInterO y ℓ)).1 - (u (n, y)).1 = 0 ∧
            (u (nextLayer n, stepInterO y ℓ)).2.1 - (u (n, y)).2.1 = 0 ∧
            (u (nextLayer n, stepInterO y ℓ)).2.2.1 - (u (n, y)).2.2.1 = 0 := by
          obtain ⟨hx1, hx2, hx3⟩ := hhor_const n y
          obtain ⟨hy1, hy2, hy3⟩ := hhor_const (nextLayer n) (stepInterO y ℓ)
          have hUn := hU_const n
          have hUn1 := hU_const (nextLayer n)
          dsimp [U_hor] at hUn hUn1
          refine ⟨?_, ?_, ?_⟩
          · have := congrArg Prod.fst (hUn1.trans hUn.symm); dsimp at this; linarith
          · have := congrArg (fun p => p.2.1) (hUn1.trans hUn.symm); dsimp at this; linarith
          · have := congrArg (fun p => p.2.2) (hUn1.trans hUn.symm); dsimp at this; linarith
        obtain ⟨hd1, hd2, hd3⟩ := hhor_cos_aux
        rw [hd1, hd2, hd3] at hx0
        have hv4 : (interContactsO ℓ).2.2.2 = layerHeight .O := by fin_cases ℓ <;> rfl
        rw [hv4] at hx0
        simp at hx0
        rcases hx0 with hh0 | hdiff
        · exfalso; exact (ne_of_gt (layerHeight_pos .O)) hh0
        · linarith
      have hb0 := hbond x 0   -- (x1, x2, x3)
      have hb3 := hbond x 3   -- (x1 - 1, x2, x3)
      have hb5 := hbond x 5   -- (x1, x2 - 1, x3)
      have hid0 : stepInterO x 0 = x := by unfold stepInterO; ext <;> simp
      have hidb3 : stepInterO x 3 = (x.1 - 1, x.2.1, x.2.2) := rfl
      have hidb5 : stepInterO x 5 = (x.1, x.2.1 - 1, x.2.2) := rfl
      rw [hid0] at hb0
      rw [hidb3] at hb3
      rw [hidb5] at hb5
      -- For `(x1, x2, x3 - 1)`: notice `stepInterO (x1 + 1, x2, x3 - 1) 4 = (x1, x2, x3)`
      -- and `stepInterO (x1 + 1, x2, x3 - 1) 3 = (x1, x2, x3 - 1)`.
      let y := (x.1 + 1, x.2.1, x.2.2 - 1)
      have hy4 := hbond y 4
      have hy3 := hbond y 3
      have hid4 : stepInterO y 4 = x := by unfold stepInterO; dsimp [y]; ext <;> ring
      have hid3 : stepInterO y 3 = (x.1, x.2.1, x.2.2 - 1) := by unfold stepInterO; dsimp [y]; ext <;> ring
      rw [hid4] at hy4
      rw [hid3] at hy3
      refine ⟨hb0, hb3, hb5, ?_⟩
      linarith
  -- From `hvert_bonds`, within layer `nextLayer 0` (and every layer), vertical displacement is constant in Torus,
  -- and equal across layers.
  have hvert_torus_const : ∀ (n : Fin M) (x : Torus), (u (n, x)).2.2.2 = (u (n, (0, 0, 0))).2.2.2 := by
    intro n
    -- Write `n = nextLayerEquiv M m` for `m = (nextLayerEquiv M).symm n`.
    let m := (nextLayerEquiv M).symm n
    have hmn : nextLayer m = n := (nextLayerEquiv M).apply_symm_apply n
    have hp1 : ∀ i1 i2 i3, (u (n, (i1 - 1, i2, i3))).2.2.2 = (u (n, (i1, i2, i3))).2.2.2 := by
      intro i1 i2 i3
      have hb := hvert_bonds m (i1, i2, i3)
      rw [hmn] at hb; linarith [hb.1, hb.2.1]
    have hp2 : ∀ i1 i2 i3, (u (n, (i1, i2 - 1, i3))).2.2.2 = (u (n, (i1, i2, i3))).2.2.2 := by
      intro i1 i2 i3
      have hb := hvert_bonds m (i1, i2, i3)
      rw [hmn] at hb; linarith [hb.1, hb.2.2.1]
    have hp3 : ∀ i1 i2 i3, (u (n, (i1, i2, i3 - 1))).2.2.2 = (u (n, (i1, i2, i3))).2.2.2 := by
      intro i1 i2 i3
      have hb := hvert_bonds m (i1, i2, i3)
      rw [hmn] at hb; linarith [hb.1, hb.2.2.2]
    intro ⟨i1, i2, i3⟩
    calc (u (n, (i1, i2, i3))).2.2.2
        = (u (n, (0, i2, i3))).2.2.2 := zmod_const_of_pred_eq (φ := fun z => (u (n, (z, i2, i3))).2.2.2) (fun z => hp1 z i2 i3) i1
      _ = (u (n, (0, 0, i3))).2.2.2 := zmod_const_of_pred_eq (φ := fun z => (u (n, (0, z, i3))).2.2.2) (fun z => hp2 0 z i3) i2
      _ = (u (n, (0, 0, 0))).2.2.2 := zmod_const_of_pred_eq (φ := fun z => (u (n, (0, 0, z))).2.2.2) (fun z => hp3 0 0 z) i3
  have hvert_layer_const : ∀ n : Fin M, (u (n, (0, 0, 0))).2.2.2 = (u (n0, (0, 0, 0))).2.2.2 :=
    fin_const_of_nextLayer_eq (ψ := fun m => (u (m, (0, 0, 0))).2.2.2) (fun n => (hvert_bonds n (0, 0, 0)).1)
  refine ⟨hE_zero, ?_⟩
  intro ⟨n, x⟩
  obtain ⟨hx1, hx2, hx3⟩ := hhor_const n x
  have hUn := hU_const n
  dsimp [U_hor] at hUn
  have hvx := hvert_torus_const n x
  have hvn := hvert_layer_const n
  have h1 := congrArg Prod.fst hUn
  have h2 := congrArg (fun p => p.2.1) hUn
  have h3 := congrArg (fun p => p.2.2) hUn
  dsimp only [] at h1 h2 h3
  ext
  · exact hx1.trans h1
  · exact hx2.trans h2
  · exact hx3.trans h3
  · exact hvx.trans hvn

end FiniteAffineJamming
