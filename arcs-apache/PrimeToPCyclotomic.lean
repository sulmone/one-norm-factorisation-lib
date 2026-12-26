/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import ResidueRestriction

@[expose] public section

open Nat NumberField Ideal
open IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped NumberField Pointwise

namespace ArcsBound

variable (q p : ℕ) [NeZero q] [Fact p.Prime]
variable (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {q} ℚ L]

/-- The cyclotomic subfield of level equal to the prime-to-p part of q. -/
noncomputable def primeToPSubfield : IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ {(zeta q ℚ L) ^ (p ^ q.factorization p)}

instance : IsCyclotomicExtension {q / p ^ q.factorization p} ℚ (primeToPSubfield q p L) := by
  letI : NeZero (q / p ^ q.factorization p) := ⟨(Nat.ordCompl_pos p (NeZero.ne q)).ne'⟩
  have h := (zeta_spec q ℚ L).pow (NeZero.pos q)
    (Nat.ordProj_mul_ordCompl_eq_self q p).symm
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ ℚ L (primeToPSubfield q p L) h).mpr rfl

theorem finrank_primeToPSubfield :
    Module.finrank (primeToPSubfield q p L) L = (p ^ q.factorization p).totient := by
  let m := q / p ^ q.factorization p
  let M := primeToPSubfield q p L
  letI : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne q)).ne'⟩
  have hPos : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
  apply Nat.eq_of_mul_eq_mul_left hPos
  calc
    m.totient * Module.finrank M L = q.totient := by
      rw [← IsCyclotomicExtension.Rat.finrank m M, Module.finrank_mul_finrank,
        IsCyclotomicExtension.Rat.finrank q L]
    _ = m.totient * (p ^ q.factorization p).totient := by
      have hq : q = p ^ q.factorization p * m :=
        (Nat.ordProj_mul_ordCompl_eq_self q p).symm
      have hCop : (p ^ q.factorization p).Coprime m :=
        (Nat.coprime_ordCompl (Fact.out : Nat.Prime p) (NeZero.ne q)).pow_left _
      rw [congrArg Nat.totient hq, Nat.totient_mul hCop, Nat.mul_comm]

theorem ramificationIdxIn_eq_totient_ordProj :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = (p ^ q.factorization p).totient := by
  let m := q / p ^ q.factorization p
  have hp : Nat.Prime p := Fact.out
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp (NeZero.ne q)
  have hq : q = p ^ q.factorization p * m :=
    (Nat.ordProj_mul_ordCompl_eq_self q p).symm
  cases h : q.factorization p with
  | zero =>
      have hpq : ¬p ∣ q := by rwa [hq, h, pow_zero, one_mul]
      rw [pow_zero, Nat.totient_one]
      exact ramificationIdxIn_eq_of_not_dvd p L hpq
  | succ k =>
      rw [ramificationIdxIn_eq q L (by simpa only [h] using hq) hm,
        Nat.totient_prime_pow_succ hp]

/-- The characters of the intersection are the characters of K with conductor prime to p. -/
theorem mem_intersection_character_iff (K : IntermediateField ℚ L) (χ : DirichletCharacter ℂ q) :
    letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
    χ ∈ intermediateFieldEquivSubgroupChar q L ℂ (K ⊓ primeToPSubfield q p L) ↔
      χ ∈ intermediateFieldEquivSubgroupChar q L ℂ K ∧ Nat.Coprime p χ.conductor := by
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
  let m := q / p ^ q.factorization p
  letI : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne q)).ne'⟩
  rw [(intermediateFieldEquivSubgroupChar q L ℂ).map_inf, Subgroup.mem_inf,
    mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd q L ℂ
      (primeToPSubfield q p L) (Nat.ordCompl_dvd q p)]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h
    exact Nat.Coprime.of_dvd_right h (Nat.coprime_ordCompl (Fact.out : Nat.Prime p) (NeZero.ne q))
  · intro h
    exact Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).mp h)

/-- The inertia at p in L fixes exactly the prime-to-p cyclotomic subfield. -/
theorem inertia_eq_primeToP_fixingSubgroup (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.inertia Gal(L/ℚ) = (primeToPSubfield q p L).fixingSubgroup := by
  let m := q / p ^ q.factorization p
  let M := primeToPSubfield q p L
  let P := Q.under (𝓞 M)
  letI : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne q)).ne'⟩
  letI : IsGalois ℚ M := IsCyclotomicExtension.isGalois {m} ℚ M
  letI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  letI : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Int.ideal_span_isMaximal_of_prime p).isPrime
  have hP : P.inertia Gal(M/ℚ) = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) P,
      ramificationIdxIn_eq_of_not_dvd p M (Nat.not_dvd_ordCompl Fact.out (NeZero.ne q))]
  have hMap := ResidueRestriction.map_inertia M L Q
  rw [ResidueRestriction.restrictIntegers_eq_restrictNormalHom, hP] at hMap
  have hLe : Q.inertia Gal(L/ℚ) ≤ M.fixingSubgroup := by
    rw [← M.restrictNormalHom_ker]
    rwa [Subgroup.map_eq_bot_iff] at hMap
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le hLe ?_ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  change Nat.card M.fixingSubgroup ≤ Nat.card (Q.inertia Gal(L/ℚ))
  rw [IsGalois.card_fixingSubgroup_eq_finrank,
    Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) Q,
    finrank_primeToPSubfield q p L, ramificationIdxIn_eq_totient_ordProj q p L]

/-- A lift of the p-power automorphism of the prime-to-p cyclotomic field generates
the decomposition group modulo inertia. -/
theorem exists_primeToP_frobenius_lift (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ),
      MulAction.stabilizer Gal(L/ℚ) Q = Q.inertia Gal(L/ℚ) ⊔ Subgroup.zpowers σ ∧
      ZMod.unitsMap (Nat.ordCompl_dvd q p) (galEquivZMod q L σ) =
        ZMod.unitOfCoprime p (Nat.coprime_ordCompl Fact.out (NeZero.ne q)) := by
  let m := q / p ^ q.factorization p
  let M := primeToPSubfield q p L
  let P := Q.under (𝓞 M)
  letI : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne q)).ne'⟩
  letI : IsGalois ℚ M := IsCyclotomicExtension.isGalois {m} ℚ M
  letI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  letI : P.IsMaximal := .of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  let D := MulAction.stabilizer Gal(L/ℚ) Q
  let r : Gal(L/ℚ) →* Gal(M/ℚ) := AlgEquiv.restrictNormalHom M
  let c := ZMod.unitOfCoprime p (Nat.coprime_ordCompl Fact.out (NeZero.ne q))
  let f := (galEquivZMod m M).symm c
  have hD : D.map r = MulAction.stabilizer Gal(M/ℚ) P := by
    simpa only [D, r, P, ← ResidueRestriction.restrictIntegers_eq_restrictNormalHom]
      using ResidueRestriction.map_stabilizer M L Q
  have hGal := galEquivZMod_stabilizer m M p P
    (Nat.coprime_ordCompl Fact.out (NeZero.ne q))
  have hfD : f ∈ D.map r := by
    rw [hD, ← Subgroup.mem_map_equiv (f := galEquivZMod m M)]
    change c ∈ (galEquivZMod m M).mapSubgroup (MulAction.stabilizer Gal(M/ℚ) P)
    rw [hGal]
    exact Subgroup.mem_zpowers c
  obtain ⟨σ, hσ, hσf⟩ := Subgroup.mem_map.mp hfD
  refine ⟨σ, ?_, ?_⟩
  · apply le_antisymm ?_ (sup_le (Ideal.inertia_le_stabilizer Q)
      (Subgroup.zpowers_le.mpr hσ))
    intro τ hτ
    have hrτ : r τ ∈ MulAction.stabilizer Gal(M/ℚ) P := hD ▸ Subgroup.mem_map_of_mem r hτ
    have ht : galEquivZMod m M (r τ) ∈ Subgroup.zpowers c := by
      rw [← hGal]
      exact Subgroup.mem_map_of_mem _ hrτ
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ht
    have hpow : r τ = r (σ ^ j) := by
      apply (galEquivZMod m M).injective
      rw [map_zpow, hσf]
      simpa [f] using hj.symm
    have hMem : τ / σ ^ j ∈ Q.inertia Gal(L/ℚ) := by
      rw [inertia_eq_primeToP_fixingSubgroup q p L Q, ← M.restrictNormalHom_ker,
        MonoidHom.mem_ker, map_div, ← hpow]
      exact div_self' _
    have hz : σ ^ j ∈ Subgroup.zpowers σ := ⟨j, rfl⟩
    have hl : Q.inertia Gal(L/ℚ) ≤ Q.inertia Gal(L/ℚ) ⊔ Subgroup.zpowers σ := le_sup_left
    have hr : Subgroup.zpowers σ ≤ Q.inertia Gal(L/ℚ) ⊔ Subgroup.zpowers σ := le_sup_right
    simpa using (Q.inertia Gal(L/ℚ) ⊔ Subgroup.zpowers σ).mul_mem (hl hMem) (hr hz)
  · rw [← galEquivZMod_restrictNormal_apply q L M (Nat.ordCompl_dvd q p)]
    change galEquivZMod m M (r σ) = c
    rw [hσf]
    exact (galEquivZMod m M).apply_symm_apply c

#print axioms inertia_eq_primeToP_fixingSubgroup
#print axioms exists_primeToP_frobenius_lift

end ArcsBound
