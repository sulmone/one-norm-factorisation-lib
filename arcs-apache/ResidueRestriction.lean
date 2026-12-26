/-
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section

namespace ResidueRestriction

open Ideal MulAction NumberField IsGaloisGroup
open scoped Pointwise

section Restriction

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [IsGalois ℚ K] [IsGalois ℚ L]

/-- The restriction on Galois groups induced by the tower of rings of integers. -/
def restrictIntegers : Gal(L/ℚ) →* Gal(K/ℚ) :=
  restrictHom Gal(L/ℚ) Gal(K/ℚ) ℤ (𝓞 K) (𝓞 L)

omit [IsScalarTower ℚ K L] in
private theorem fixingSubgroup_le_ker :
    fixingSubgroup Gal(L/ℚ) (Set.range (algebraMap (𝓞 K) (𝓞 L))) ≤
      (restrictIntegers K L).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  apply (IsGaloisGroup.faithful (G := Gal(K/ℚ)) (A := ℤ) (B := 𝓞 K)).eq_of_smul_eq_smul
  intro x
  apply RingOfIntegers.algebraMap.injective K L
  rw [one_smul, restrictIntegers, algebraMap_restrictHom_smul]
  exact (mem_fixingSubgroup_iff Gal(L/ℚ)).mp hg _ ⟨x, rfl⟩

omit [IsScalarTower ℚ K L] in
/-- Restriction maps the stabilizer of a prime ideal onto the stabilizer of its contraction. -/
theorem map_stabilizer (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (stabilizer Gal(L/ℚ) Q).map (restrictIntegers K L) =
      stabilizer Gal(K/ℚ) (Q.under (𝓞 K)) := by
  let H := fixingSubgroup Gal(L/ℚ) (Set.range (algebraMap (𝓞 K) (𝓞 L)))
  have : IsGaloisGroup H (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isScalarTower Gal(L/ℚ) ℤ (𝓞 L) (𝓞 K)
  exact Ideal.map_stabilizer_of_surjective (restrictIntegers K L) H (Q.under (𝓞 K)) Q
    (restrictHom_surjective Gal(L/ℚ) Gal(K/ℚ) ℤ (𝓞 K) (𝓞 L))
    (fixingSubgroup_le_ker K L)
    (algebraMap_restrictHom_smul Gal(L/ℚ) Gal(K/ℚ) ℤ (𝓞 K) (𝓞 L))

omit [IsScalarTower ℚ K L] in
/-- Restriction maps inertia onto the inertia group of the contracted prime. -/
theorem map_inertia (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (Q.inertia Gal(L/ℚ)).map (restrictIntegers K L) =
      (Q.under (𝓞 K)).inertia Gal(K/ℚ) := by
  let H := fixingSubgroup Gal(L/ℚ) (Set.range (algebraMap (𝓞 K) (𝓞 L)))
  have : IsGaloisGroup H (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isScalarTower Gal(L/ℚ) ℤ (𝓞 L) (𝓞 K)
  exact Ideal.map_inertia_of_surjective (restrictIntegers K L) H (Q.under (𝓞 K)) Q
    (restrictHom_surjective Gal(L/ℚ) Gal(K/ℚ) ℤ (𝓞 K) (𝓞 L))
    (fixingSubgroup_le_ker K L)
    (algebraMap_restrictHom_smul Gal(L/ℚ) Gal(K/ℚ) ℤ (𝓞 K) (𝓞 L))

/-- The ring-theoretic restriction agrees with restriction of field automorphisms. -/
theorem restrictIntegers_eq_restrictNormalHom :
    restrictIntegers K L = AlgEquiv.restrictNormalHom K := by
  ext g : 1
  apply (IsGaloisGroup.faithful (G := Gal(K/ℚ)) (A := ℤ) (B := 𝓞 K)).eq_of_smul_eq_smul
  intro x
  apply RingOfIntegers.algebraMap.injective K L
  rw [restrictIntegers, algebraMap_restrictHom_smul]
  apply RingOfIntegers.coe_injective
  change g (algebraMap K L (x : K)) =
    algebraMap K L (g.restrictNormal K (x : K))
  exact (g.restrictNormal_commutes K (x : K)).symm

end Restriction

section Frobenius

open scoped IsMulCommutative

attribute [local instance] Ideal.Quotient.field

variable (K : Type*) [Field K] [NumberField K]
  (p : Ideal ℤ) [p.IsMaximal] (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver p]

private instance finiteResidueExtension : Module.Finite (ℤ ⧸ p) ((𝓞 K) ⧸ P) :=
  Module.Finite.of_restrictScalars_finite ℤ _ _

/-- The Frobenius automorphism of the residue field over the residue field of the rational prime. -/
def residueFrobenius [NeZero p] : Gal(((𝓞 K) ⧸ P)/(ℤ ⧸ p)) :=
  letI : Fintype (ℤ ⧸ p) := Fintype.ofFinite _
  FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ p) ((𝓞 K) ⧸ P)

omit [NumberField K] in
theorem residueFrobenius_apply [NeZero p] (x : (𝓞 K) ⧸ P) :
    residueFrobenius K p P x = x ^ Nat.card (ℤ ⧸ p) := by
  let : Fintype (ℤ ⧸ p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The residue Frobenius lifts to the stabilizer of the prime ideal. -/
theorem exists_frobenius_lift [IsGalois ℚ K] [NeZero p] :
    ∃ g : stabilizer Gal(K/ℚ) P,
      Ideal.Quotient.stabilizerHom P p Gal(K/ℚ) g = residueFrobenius K p P :=
  Ideal.Quotient.stabilizerHom_surjective Gal(K/ℚ) p P _

variable [IsAbelianGalois ℚ K]

omit [p.IsMaximal] [P.IsMaximal] in
/-- The class of a lift to the stabilizer has the same order as its action on the residue field. -/
theorem orderOf_modInertia_eq (g : stabilizer Gal(K/ℚ) P) :
    orderOf (QuotientGroup.mk' (P.inertia Gal(K/ℚ)) (g : Gal(K/ℚ))) =
      orderOf (Ideal.Quotient.stabilizerHom P p Gal(K/ℚ) g) := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [← map_pow, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    ← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom, ← Ideal.coe_mem_inertia]
  rfl

/-- A lift of residue Frobenius has order equal to the inertia degree modulo inertia. -/
theorem orderOf_frobenius_lift [NeZero p] [NeZero P] (g : stabilizer Gal(K/ℚ) P)
    (hg : Ideal.Quotient.stabilizerHom P p Gal(K/ℚ) g = residueFrobenius K p P) :
    orderOf (QuotientGroup.mk' (P.inertia Gal(K/ℚ)) (g : Gal(K/ℚ))) = P.inertiaDeg ℤ := by
  rw [orderOf_modInertia_eq K p P, hg, inertiaDeg_eq_of_isMaximal p P]
  let : Fintype (ℤ ⧸ p) := Fintype.ofFinite _
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ p) ((𝓞 K) ⧸ P)

/-- The number of primes above the rational prime is the order of the Galois group
modulo inertia divided by the inertia degree. -/
theorem ncard_primesOver_eq_card_modInertia_div [NeZero p] :
    (p.primesOver (𝓞 K)).ncard =
      Nat.card (Gal(K/ℚ) ⧸ P.inertia Gal(K/ℚ)) / P.inertiaDeg ℤ := by
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(K/ℚ)) p P
  have hcard : (p.primesOver (𝓞 K)).ncard * P.inertiaDeg ℤ =
      Nat.card (Gal(K/ℚ) ⧸ P.inertia Gal(K/ℚ)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (P.inertia Gal(K/ℚ)) from Nat.card_pos)
    change Nat.card (P.inertia Gal(K/ℚ)) * ((p.primesOver (𝓞 K)).ncard * P.inertiaDeg ℤ) =
      Nat.card (P.inertia Gal(K/ℚ)) * (P.inertia Gal(K/ℚ)).index
    rw [Subgroup.card_mul_index]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  rw [← hcard, Nat.mul_div_cancel _ (P.inertiaDeg_pos ℤ)]

/-- Any element generating the stabilizer modulo inertia has order equal to the inertia degree. -/
theorem orderOf_modInertia_eq_of_sup_zpowers [NeZero p] (σ : Gal(K/ℚ))
    (hgen : stabilizer Gal(K/ℚ) P = P.inertia Gal(K/ℚ) ⊔ Subgroup.zpowers σ) :
    orderOf (QuotientGroup.mk' (P.inertia Gal(K/ℚ)) σ) = P.inertiaDeg ℤ := by
  let D := stabilizer Gal(K/ℚ) P
  let I := P.inertia Gal(K/ℚ)
  let q := QuotientGroup.mk' I
  have hzero : I.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, show q.ker = I from QuotientGroup.ker_mk' I]
  have hmap : D.map q = Subgroup.zpowers (q σ) := by
    change (stabilizer Gal(K/ℚ) P).map q = _
    rw [hgen, Subgroup.map_sup, show (P.inertia Gal(K/ℚ)).map q = ⊥ from hzero,
      bot_sup_eq, MonoidHom.map_zpowers]
  have hrel : I.relIndex D = orderOf (q σ) := by
    calc
      I.relIndex D = q.ker.relIndex D := by rw [show q.ker = I from QuotientGroup.ker_mk' I]
      _ = Nat.card (D.map q) := Subgroup.relIndex_ker D q
      _ = orderOf (q σ) := by rw [hmap, Nat.card_zpowers]
  have h := (I.subgroupOf D).card_mul_index
  change Nat.card (I.subgroupOf D) * I.relIndex D = Nat.card D at h
  have hID : I ≤ D := Ideal.inertia_le_stabilizer P
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hID).toEquiv, hrel] at h
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K/ℚ)) p P
  change Nat.card D = Nat.card I * P.inertiaDeg ℤ at hcard
  exact Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card I from Nat.card_pos) (h.trans hcard)

/-- Count the primes using any generator of the stabilizer modulo inertia. -/
theorem ncard_primesOver_eq_card_modInertia_div_orderOf [NeZero p] (σ : Gal(K/ℚ))
    (hgen : stabilizer Gal(K/ℚ) P = P.inertia Gal(K/ℚ) ⊔ Subgroup.zpowers σ) :
    (p.primesOver (𝓞 K)).ncard =
      Nat.card (Gal(K/ℚ) ⧸ P.inertia Gal(K/ℚ)) /
        orderOf (QuotientGroup.mk' (P.inertia Gal(K/ℚ)) σ) := by
  rw [orderOf_modInertia_eq_of_sup_zpowers K p P σ hgen]
  exact ncard_primesOver_eq_card_modInertia_div K p P

end Frobenius

section ResidueTower

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]

attribute [local instance] Ideal.Quotient.field

/-- Restrict a stabilizer element to the stabilizer of a prime below it. -/
def restrictStabilizer (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P] :
    stabilizer Gal(L/ℚ) Q →* stabilizer Gal(K/ℚ) P :=
  ((restrictIntegers K L).comp (stabilizer Gal(L/ℚ) Q).subtype).codRestrict _
    (fun g => by
      rw [over_def Q P, ← map_stabilizer K L Q]
      exact ⟨g.1, g.2, rfl⟩)

/-- A lift of residue Frobenius restricts to a lift of residue Frobenius of the prime below it. -/
theorem restrictStabilizer_frobenius
    (p : Ideal ℤ) [p.IsMaximal] [NeZero p]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver p]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P] [Q.LiesOver p]
    (g : stabilizer Gal(L/ℚ) Q)
    (hg : Ideal.Quotient.stabilizerHom Q p Gal(L/ℚ) g = residueFrobenius L p Q) :
    Ideal.Quotient.stabilizerHom P p Gal(K/ℚ) (restrictStabilizer K L P Q g) =
      residueFrobenius K p P := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let a := algebraMap ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q)
  apply (FaithfulSMul.algebraMap_injective ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q))
  change a (Ideal.Quotient.stabilizerHom P p Gal(K/ℚ) (restrictStabilizer K L P Q g)
    (Ideal.Quotient.mk P x)) = a (residueFrobenius K p P (Ideal.Quotient.mk P x))
  calc
    _ = Ideal.Quotient.stabilizerHom Q p Gal(L/ℚ) g (a (Ideal.Quotient.mk P x)) := by
      simp only [a, Ideal.Quotient.stabilizerHom_apply, Ideal.Quotient.algebraMap_mk_of_liesOver]
      change Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 L) (restrictIntegers K L g.1 • x)) =
        Ideal.Quotient.mk Q (g.1 • algebraMap (𝓞 K) (𝓞 L) x)
      rw [restrictIntegers, algebraMap_restrictHom_smul]
    _ = _ := by rw [hg, residueFrobenius_apply, residueFrobenius_apply, map_pow]

end ResidueTower
end ResidueRestriction

#print axioms ResidueRestriction.map_stabilizer
#print axioms ResidueRestriction.map_inertia
#print axioms ResidueRestriction.ncard_primesOver_eq_card_modInertia_div_orderOf
