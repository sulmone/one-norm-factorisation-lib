/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open DirichletCharacter Nat NumberField
open IsCyclotomicExtension.Rat

namespace ArcsBound

/-- Conductor divisibility by the prime-to-p part is exactly coprimality with p. -/
theorem conductor_dvd_ordCompl_iff {q p : ℕ} [NeZero q] (hp : Nat.Prime p)
    (χ : DirichletCharacter ℂ q) :
    χ.conductor ∣ (q / p ^ q.factorization p) ↔ Nat.Coprime p χ.conductor := by
  constructor
  · intro h
    exact Nat.Coprime.of_dvd_right h (Nat.coprime_ordCompl hp (NeZero.ne q))
  · intro h
    exact Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level
      ((Nat.Prime.coprime_iff_not_dvd hp).mp h)

/-- Characters outside the prime-to-p part contribute the identity Euler factor at p. -/
theorem primitiveCharacter_apply_prime_eq_zero {q p : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (h : ¬Nat.Coprime p χ.conductor) :
    χ.primitiveCharacter p = 0 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [← Int.cast_natCast, DirichletCharacter.apply_eq_zero_iff]
  simpa only [Nat.isCoprime_iff_coprime] using h

/-- Evaluation at a lift of Frobenius at a level prime to p gives the primitive value at p. -/
theorem primitiveCharacter_apply_of_unitsMap {q m p : ℕ} [NeZero q]
    (hDiv : m ∣ q) (hCop : Nat.Coprime p m) (ψ : DirichletCharacter ℂ m)
    (u : (ZMod q)ˣ) (hu : ZMod.unitsMap hDiv u = ZMod.unitOfCoprime p hCop) :
    (changeLevel hDiv ψ).primitiveCharacter p = (changeLevel hDiv ψ) u := by
  rw [← Int.cast_natCast, primitiveCharacter_changeLevel_apply hDiv,
    primitiveCharacter_apply_of_isCoprime ψ (Nat.isCoprime_iff_coprime.mpr hCop),
    Int.cast_natCast, changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val, hu,
    ZMod.coe_unitOfCoprime] <;> exact hDiv

end ArcsBound

#print axioms ArcsBound.conductor_dvd_ordCompl_iff
#print axioms ArcsBound.primitiveCharacter_apply_of_unitsMap
