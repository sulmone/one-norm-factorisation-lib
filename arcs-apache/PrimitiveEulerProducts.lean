/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

open scoped BigOperators
open Nat

namespace ArcsBound

/-- A finite family of primitive L-functions has the Euler product of the products of its local factors. -/
theorem hasProd_primitiveLFunctions {q : ℕ} [NeZero q]
    (characters : Finset (DirichletCharacter ℂ q)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Primes =>
      ∏ χ ∈ characters, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹)
      (∏ χ ∈ characters,
        letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        χ.primitiveCharacter.LFunction s) := by
  apply hasProd_prod
  intro χ _
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact χ.primitiveCharacter.LSeries_eulerProduct_hasProd hs

end ArcsBound

#print axioms ArcsBound.hasProd_primitiveLFunctions
