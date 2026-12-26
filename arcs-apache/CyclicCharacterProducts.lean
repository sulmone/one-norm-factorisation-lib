/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

open scoped BigOperators

namespace ArcsBound

theorem prod_sub_primitiveRoot_mul {n : ℕ} {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (∏ i : Fin n, (1 - ζ ^ (i : ℕ) * z)) = 1 - z ^ n := by
  have h := X_pow_sub_C_eq_prod (α := z) hζ hn rfl
  have hEval := congrArg (Polynomial.eval (1 : ℂ)) h
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ 1 - ζ ^ i * z)]
  simpa [Polynomial.eval_prod] using hEval.symm

private noncomputable def powersOfPrimitiveRoot {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : Fin n ≃ rootsOfUnity n ℂ :=
  Equiv.ofBijective (fun i ↦ rootsOfUnity.mkOfPowEq (ζ ^ (i : ℕ))
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])) <| by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply Fin.ext
      apply hζ.pow_inj i.isLt j.isLt
      exact congrArg (fun x : rootsOfUnity n ℂ ↦ (x.val : ℂ)) hij
    · rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
        Complex.card_rootsOfUnity]

theorem prod_sub_character_mul {G : Type*} [CommGroup G] [Fintype G] (a : G) (z : ℂ) :
    letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    (∏ χ : G →* ℂˣ, (1 - (χ a : ℂ) * z)) =
      (1 - z ^ orderOf a) ^ (Fintype.card G / orderOf a) := by
  classical
  letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let n := orderOf a
  letI : NeZero n := ⟨(orderOf_pos a).ne'⟩
  letI : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite _
  let C := Subgroup.zpowers a
  let gen : C := ⟨a, Subgroup.mem_zpowers a⟩
  have hGen (x : C) : x ∈ Subgroup.zpowers gen := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact ⟨k, Subtype.ext hk⟩
  have hOrder : orderOf gen = n := Subgroup.orderOf_mk _ _
  let f : (G →* ℂˣ) →* rootsOfUnity n ℂ :=
    (MonoidHom.eval a).codRestrict _ fun χ ↦ by
      change χ a ^ orderOf a = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hf : Function.Surjective f := by
    intro r
    have hr' : orderOf r.val ∣ orderOf gen := by
      rw [hOrder, orderOf_dvd_iff_pow_eq_one]
      exact r.property
    obtain ⟨χ, hχ⟩ := MonoidHom.domRestrict_surjective ℂ C
      (monoidHomOfForallMemZpowers hGen hr')
    refine ⟨χ, Subtype.ext ?_⟩
    change χ a = r.val
    have h := DFunLike.congr_fun hχ gen
    exact h.trans (monoidHomOfForallMemZpowers_apply_gen hGen hr')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  let e := powersOfPrimitiveRoot hζ
  have hK : Nat.card f.ker = Fintype.card G / n := by
    have h := Subgroup.card_ker_mul_card_of_surjective hf
    rw [Complex.card_rootsOfUnity, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ] at h
    rw [← Nat.card_eq_fintype_card (α := G), ← h, Nat.mul_div_cancel _ (NeZero.pos n)]
  have hFiber (r : rootsOfUnity n ℂ) :
      Fintype.card {χ // f χ = r} = Nat.card f.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (f.fiberEquivKerOfSurjective hf r)
  change (∏ χ : G →* ℂˣ, (1 - ((f χ).val : ℂ) * z)) = _
  calc
    _ = ∏ r : rootsOfUnity n ℂ, ∏ _ : {χ // f χ = r}, (1 - (r.val : ℂ) * z) :=
      (Fintype.prod_fiberwise' (⇑f) (fun r ↦ 1 - (r.val : ℂ) * z)).symm
    _ = ∏ r : rootsOfUnity n ℂ, (1 - (r.val : ℂ) * z) ^ Nat.card f.ker := by
      simp only [Finset.prod_const, Finset.card_univ, hFiber]
    _ = (∏ r : rootsOfUnity n ℂ, (1 - (r.val : ℂ) * z)) ^ Nat.card f.ker := by
      rw [Finset.prod_pow]
    _ = _ := by
      rw [hK]
      congr 1
      rw [← e.prod_comp (fun r ↦ 1 - (r.val : ℂ) * z)]
      exact prod_sub_primitiveRoot_mul hζ (NeZero.pos n)

#print axioms prod_sub_character_mul

end ArcsBound
