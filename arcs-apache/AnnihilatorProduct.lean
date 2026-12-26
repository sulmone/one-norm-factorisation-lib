/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import CyclicCharacterProducts

@[expose] public section

open scoped BigOperators

namespace ArcsBound

variable {q : ℕ} [NeZero q]

private noncomputable def annihilatorEquiv (H : Subgroup (ZMod q)ˣ) :
    (((ZMod q)ˣ ⧸ H) →* ℂˣ) ≃ {χ : DirichletCharacter ℂ q // ∀ u ∈ H, χ u = 1} where
  toFun ψ := ⟨MulChar.ofUnitHom (ψ.comp (QuotientGroup.mk' H)), by
    intro u hu
    have hq : (u : (ZMod q)ˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    simp [MulChar.ofUnitHom, hq]⟩
  invFun χ := QuotientGroup.lift H χ.val.toUnitHom (by
    intro u hu
    rw [MonoidHom.mem_ker]
    apply Units.ext
    simpa [MulChar.toUnitHom_eq] using χ.2 u hu)
  left_inv ψ := by
    apply MonoidHom.ext
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective H x
    simp
  right_inv χ := by
    apply Subtype.ext
    ext u : 1
    simp

theorem prod_sub_annihilator (H : Subgroup (ZMod q)ˣ) (u : (ZMod q)ˣ) (z : ℂ) :
    letI : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
    letI : DecidablePred (fun χ : DirichletCharacter ℂ q ↦ ∀ v ∈ H, χ v = 1) :=
      Classical.decPred _
    (∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ ∀ v ∈ H, χ v = 1), (1 - χ u * z)) =
      (1 - z ^ orderOf (QuotientGroup.mk' H u)) ^
        (Nat.card ((ZMod q)ˣ ⧸ H) / orderOf (QuotientGroup.mk' H u)) := by
  classical
  letI : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  letI : Fintype ((ZMod q)ˣ ⧸ H) := Fintype.ofFinite _
  let e := annihilatorEquiv H
  letI : Finite (((ZMod q)ˣ ⧸ H) →* ℂˣ) := Finite.of_injective e e.injective
  letI : Fintype (((ZMod q)ˣ ⧸ H) →* ℂˣ) := Fintype.ofFinite _
  rw [Finset.prod_subtype (p := fun χ : DirichletCharacter ℂ q ↦ ∀ v ∈ H, χ v = 1)
    _ (by simp), ← e.prod_comp (fun χ ↦ 1 - χ.1 u * z)]
  simp only [e, annihilatorEquiv, Equiv.coe_fn_mk, MulChar.ofUnitHom_coe,
    MonoidHom.comp_apply]
  simpa only [Nat.card_eq_fintype_card] using
    (prod_sub_character_mul (QuotientGroup.mk' H u) z)

#print axioms prod_sub_annihilator

end ArcsBound
