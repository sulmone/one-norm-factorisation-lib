/-
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat

@[expose] public section

noncomputable section

namespace DedekindEulerProducts

open Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid Filter Asymptotics
open scoped BigOperators Topology

variable (K : Type*) [Field K] [NumberField K]

/-- The positive prime generating the restriction of a nonzero prime ideal to the integers. -/
def rationalPrime (P : HeightOneSpectrum (𝓞 K)) : {p : ℕ // p.Prime} := by
  letI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  exact ⟨(P.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime P.asIdeal⟩

private theorem subtype_heq {α : Type*} {p q : α → Prop} (h : p = q)
    {x : Subtype p} {y : Subtype q} (hval : x.val = y.val) : HEq x y := by
  subst q
  exact heq_of_eq (Subtype.ext hval)

/-- The primes of a number field, indexed by the rational primes below them. -/
def primeIdealEquiv :
    (Σ p : {p : ℕ // p.Prime}, (span {(p.1 : ℤ)}).primesOver (𝓞 K)) ≃
      HeightOneSpectrum (𝓞 K) where
  toFun := fun ⟨p, P⟩ =>
    ⟨P.1, P.2.1, ne_bot_of_mem_primesOver (by simp [p.2.ne_zero]) P.2⟩
  invFun := fun P => ⟨rationalPrime K P, ⟨P.asIdeal, P.isPrime, inferInstanceAs
    (P.asIdeal.LiesOver (span {((P.asIdeal.under ℤ).absNorm : ℤ)}))⟩⟩
  left_inv := by
    rintro ⟨p, P⟩
    have h : rationalPrime K ⟨P.1, P.2.1,
        ne_bot_of_mem_primesOver (by simp [p.2.ne_zero]) P.2⟩ = p := by
      let : P.1.LiesOver (span {(p.1 : ℤ)}) := P.2.2
      apply Subtype.ext
      change (P.1.under ℤ).absNorm = p.1
      rw [← over_def P.1 (span {(p.1 : ℤ)})]
      simp
    exact Sigma.ext h (subtype_heq (congrArg
      (fun r : {p : ℕ // p.Prime} => fun I => I ∈ (span {(r.1 : ℤ)}).primesOver (𝓞 K)) h) rfl)
  right_inv := fun _ => rfl

/-- The Euler factor at a rational prime in a Galois number field. -/
def rationalEulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (((span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℂ) * (-s)))⁻¹ ^
    ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard

/-- Group a convergent product over prime ideals into factors over rational primes. -/
theorem hasProd_grouped [IsGalois ℚ K] (s z : ℂ)
    (h : HasProd (fun P : HeightOneSpectrum (𝓞 K) =>
      (1 - (P.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) z) :
    HasProd (fun p : {p : ℕ // p.Prime} => rationalEulerFactor K p.1 s) z := by
  apply ((primeIdealEquiv K).hasProd_iff.mpr h).sigma
  intro p
  let : Fact p.1.Prime := ⟨p.2⟩
  let q : Ideal ℤ := span {(p.1 : ℤ)}
  have : q.IsMaximal := inferInstanceAs ((span {(p.1 : ℤ)}).IsMaximal)
  have hnorm (P : q.primesOver (𝓞 K)) : P.1.absNorm = p.1 ^ q.inertiaDegIn (𝓞 K) := by
    let : P.1.IsPrime := P.2.1
    let : P.1.LiesOver q := P.2.2
    rw [inertiaDegIn_eq_inertiaDeg q P.1 Gal(K/ℚ)]
    exact (pow_inertiaDeg p.1 P.1).symm
  let c : ℂ := (1 - (p.1 : ℂ) ^ ((q.inertiaDegIn (𝓞 K) : ℂ) * (-s)))⁻¹
  have hfactor (P : q.primesOver (𝓞 K)) :
      (1 - (((primeIdealEquiv K) ⟨p, P⟩).asIdeal.absNorm : ℂ) ^ (-s))⁻¹ = c := by
    change (1 - (P.1.absNorm : ℂ) ^ (-s))⁻¹ = c
    rw [hnorm, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  have hfinite := hasProd_fintype (fun _ : q.primesOver (𝓞 K) => c)
  rw [Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard] at hfinite
  exact hfinite.congr_fun hfactor

private def idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

-- The asymptotic count of integral ideals bounds the partial sums of the coefficients.
private theorem idealCount_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  let A (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n}
  have hA : A =O[atTop] fun n : ℕ => (n : ℝ) := by
    have h := (Ideal.tendsto_norm_le_div_atTop K).comp tendsto_natCast_atTop_atTop
    have he : ∀ᶠ n : ℕ in atTop, (n : ℝ) = 0 → A n = 0 := by
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn using by simp [hn]
    refine isBigO_of_div_tendsto_nhds he (dedekindZeta_residue K) ?_
    change Tendsto (fun n : ℕ => A n / n) atTop (𝓝 (dedekindZeta_residue K))
    simpa only [A, Function.comp_def, Nat.cast_le, dedekindZeta_residue_def] using h
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) = A n - 1 := by
    have hc : 1 + (∑ k ∈ Finset.Icc 1 n, idealCount K k) =
        Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n} := by
      rw [show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
        show 1 = idealCount K 0 by simp [idealCount],
        add_comm, Finset.sum_Ioc_add_eq_sum_Icc n.zero_le]
      simp_rw [idealCount, ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
      simp [Set.coe_eq_subtype]
    have hcR := congrArg (fun k : ℕ => (k : ℝ)) hc
    push_cast at hcR
    change 1 + (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) = A n at hcR
    linarith
  have hconst : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa using hn
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1)
    (by simpa only [Real.rpow_one, hsum] using hA.sub hconst)
    (fun n => Nat.cast_nonneg (idealCount K n)) zero_le_one hs
  simpa only [Complex.ofReal_natCast] using h

private def idealTerm (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := LSeries.term 1 s I.absNorm

-- Absolute convergence allows the sum over ideal norms to be indexed by the ideals themselves.
private theorem idealTerm_summable_and_tsum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) => ‖idealTerm K s I‖) ∧
      (∑' I : Ideal (𝓞 K), idealTerm K s I) = dedekindZeta K s := by
  classical
  let t (n : ℕ) : Set (Ideal (𝓞 K)) := {I | absNorm I = n}
  let (n : ℕ) : Fintype (t n) := (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have hcount (n : ℕ) : Fintype.card (t n) = idealCount K n :=
    Nat.card_eq_fintype_card.symm
  have hterm (n : ℕ) :
      LSeries.term (fun k => (idealCount K k : ℂ)) s n =
        (idealCount K n : ℂ) * LSeries.term 1 s n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [LSeries.term_of_ne_zero hn, div_eq_mul_inv]
  have hI (n : ℕ) (I : t n) : absNorm I.val = n := I.2
  have hfiber (n : ℕ) :
      (∑' I : t n, idealTerm K s I) = LSeries.term (fun k => (idealCount K k : ℂ)) s n := by
    simp only [tsum_fintype, idealTerm, hI, Finset.sum_const,
      Finset.card_univ, hcount, nsmul_eq_mul, hterm]
  have hnormfiber (n : ℕ) :
      (∑' I : t n, ‖idealTerm K s I‖) =
        ‖LSeries.term (fun k => (idealCount K k : ℂ)) s n‖ := by
    simp only [tsum_fintype, idealTerm, hI, Finset.sum_const,
      Finset.card_univ, hcount, nsmul_eq_mul, hterm, norm_mul, Complex.norm_natCast]
  have hn : Summable (fun I : Ideal (𝓞 K) => ‖idealTerm K s I‖) :=
    ((summable_partition (fun _ => norm_nonneg _) (s := t)
      (fun I => ⟨I.absNorm, rfl, fun _ h => h.symm⟩))).mpr
      ⟨fun _ => (hasSum_fintype _).summable, by
        simpa only [hnormfiber] using (idealCount_summable K hs).norm⟩
  refine ⟨hn, ?_⟩
  have h := hn.of_norm.hasSum.tsum_fiberwise absNorm
  have h' := h.congr_fun (fun n => (hfiber n).symm)
  exact h'.tsum_eq.symm

private abbrev PrimeIdeal := HeightOneSpectrum (𝓞 K)

private def idealOfExponents (e : PrimeIdeal K →₀ ℕ) : {I : Ideal (𝓞 K) // I ≠ ⊥} :=
  ⟨e.prod (fun P n => P.asIdeal ^ n),
    Finsupp.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.ne_bot⟩

omit [NumberField K] in
private theorem idealOfExponents_eq_multiset (e : PrimeIdeal K →₀ ℕ) :
    (idealOfExponents K e).val = (e.toMultiset.map HeightOneSpectrum.asIdeal).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index_inj HeightOneSpectrum.asIdeal_injective]
  rfl

-- Unique factorization identifies each nonzero ideal with its finitely supported exponents.
private def exponentsEquiv :
    (PrimeIdeal K →₀ ℕ) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} := by
  classical
  refine Equiv.ofBijective (idealOfExponents K) ⟨?_, ?_⟩
  · intro e f h
    have hfac (x : PrimeIdeal K →₀ ℕ) :
        normalizedFactors (idealOfExponents K x).val =
          x.toMultiset.map HeightOneSpectrum.asIdeal := by
      rw [idealOfExponents_eq_multiset]
      apply normalizedFactors_prod_of_prime
      intro I hI
      obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp hI
      exact P.prime
    have hm := congrArg (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
      normalizedFactors I.val) h
    rw [hfac, hfac] at hm
    exact Multiset.toFinsupp.symm.injective (Multiset.map_injective
      HeightOneSpectrum.asIdeal_injective hm)
  · intro I
    let m := normalizedFactors I.val
    let M : Multiset (PrimeIdeal K) := m.pmap
      (fun P h => HeightOneSpectrum.ofPrime (prime_of_normalized_factor P h)) (fun _ h => h)
    refine ⟨M.toFinsupp, Subtype.ext ?_⟩
    rw [idealOfExponents_eq_multiset, Multiset.toFinsupp_toMultiset]
    have hM : M.map HeightOneSpectrum.asIdeal = m := by
      simp [M, Multiset.map_pmap, Multiset.pmap_eq_map]
    rw [hM, prod_normalizedFactors_eq_self I.2]

private def normPower (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (I.absNorm : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' I J := by
    change (((I * J).absNorm : ℕ) : ℂ) ^ (-s) = (I.absNorm : ℂ) ^ (-s) *
      (J.absNorm : ℂ) ^ (-s)
    rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

private theorem normPower_idealOfExponents (s : ℂ) (e : PrimeIdeal K →₀ ℕ) :
    normPower K s (idealOfExponents K e).1 =
      e.prod (fun P n => ((P.asIdeal.absNorm : ℂ) ^ (-s)) ^ n) := by
  change normPower K s (e.prod (fun P n => P.asIdeal ^ n)) = _
  simp only [map_finsuppProd, map_pow]
  rfl

-- Exhaust a finite product of geometric series by bounding every exponent.
private theorem tsum_pi_pow {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (h : Summable fun e : ι → ℕ => ‖∏ i, a i ^ e i‖) :
    (∑' e : ι → ℕ, ∏ i, a i ^ e i) = ∏ i, (1 - a i)⁻¹ := by
  classical
  let B (n : ℕ) := Fintype.piFinset fun _ : ι => Finset.range n
  let f (n : ℕ) (e : ι → ℕ) : ℂ := if e ∈ B n then ∏ i, a i ^ e i else 0
  have hf (e : ι → ℕ) : Tendsto (fun n => f n e) atTop (𝓝 (∏ i, a i ^ e i)) := by
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ n : ℕ in atTop, ∀ i, e i < n :=
      eventually_all.mpr fun i => eventually_gt_atTop (e i)
    filter_upwards [he] with n hn
    have hb : e ∈ B n := Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hn i)
    simp [f, hb]
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) h hf
    (Eventually.of_forall fun n e => by
      by_cases he : e ∈ B n
      · simp only [f, ite_eq_left he, le_refl]
      · simpa only [f, ite_eq_right he, norm_zero] using norm_nonneg (∏ i, a i ^ e i))
  have hgeom := tendsto_finsetProd Finset.univ fun i _ =>
    (hasSum_geometric_of_norm_lt_one (ha i)).tendsto_sum_nat
  have hsum (n : ℕ) : (∑' e, f n e) = ∏ i, ∑ j ∈ Finset.range n, a i ^ j := by
    rw [tsum_eq_sum (s := B n) (fun e he => by simp [f, he]), Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun e he => by
      change e ∈ B n at he
      exact ite_eq_left he
  refine tendsto_nhds_unique hlim ?_
  exact hgeom.congr' (Eventually.of_forall fun n => (hsum n).symm)

-- Exhaust the finitely supported exponents by restricting their support to finite sets.
set_option maxHeartbeats 1000000 in
private theorem hasProd_finsupp {ι : Type*} (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1)
    (h : Summable fun e : ι →₀ ℕ => ‖e.prod (fun i n => a i ^ n)‖) :
    HasProd (fun i => (1 - a i)⁻¹) (∑' e : ι →₀ ℕ, e.prod (fun i n => a i ^ n)) := by
  classical
  let T (e : ι →₀ ℕ) : ℂ := e.prod (fun i n => a i ^ n)
  let f (S : Finset ι) (e : ι →₀ ℕ) : ℂ := if e.support ⊆ S then T e else 0
  have hf (e : ι →₀ ℕ) : Tendsto (fun S => f S e) atTop (𝓝 (T e)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop e.support] with S hS
    simp [f, show e.support ⊆ S from hS]
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) h hf
    (Eventually.of_forall fun S e => by
      by_cases he : e.support ⊆ S <;> simp [f, T, he])
  have hfinite (S : Finset ι) : (∑' e, f S e) = ∏ i ∈ S, (1 - a i)⁻¹ := by
    let V : Set (ι →₀ ℕ) := {e | ↑e.support ⊆ (↑S : Set ι)}
    let E : V ≃ (S → ℕ) :=
      (Finsupp.restrictSupportEquiv (↑S : Set ι) ℕ).trans Finsupp.equivFunOnFinite
    have hc (e : V) : T e.val = ∏ i : S, a i ^ (E e i) := by
      let R : S →₀ ℕ := e.val.subtypeDomain (fun i => i ∈ S)
      have hr : R.prod (fun i n => a i ^ n) = ∏ i : S, a i ^ (R i) :=
        Finsupp.prod_fintype R _ (fun i => pow_zero (a i))
      calc
        T e.val = R.prod (fun i n => a i ^ n) :=
          (Finsupp.prod_subtypeDomain_index (p := fun i => i ∈ S)
            (h := fun i n => a i ^ n) e.2).symm
        _ = ∏ i : S, a i ^ (R i) := hr
        _ = ∏ i : S, a i ^ (E e i) := rfl
    have hS : (∑' e, f S e) = ∑' e : V, T e.val := by
      rw [tsum_subtype]
      apply tsum_congr
      intro e
      have he : e ∈ V ↔ e.support ⊆ S := Iff.rfl
      by_cases hb : e.support ⊆ S
      · rw [Set.indicator_of_mem (he.mpr hb), show f S e = T e from ite_eq_left hb]
      · rw [Set.indicator_of_notMem (he.not.mpr hb), show f S e = 0 from ite_eq_right hb]
    have hn : Summable fun e : S → ℕ => ‖∏ i : S, a i ^ e i‖ := by
      apply E.summable_iff.mp
      change Summable (fun e : V => ‖∏ i : S, a i ^ (E e i)‖)
      simp_rw [← hc]
      exact h.subtype (· ∈ V)
    calc
      (∑' e, f S e) = ∑' e : V, T e.val := hS
      _ = ∑' e : S → ℕ, ∏ i : S, a i ^ e i := by
        simp only [hc]
        exact E.tsum_eq (fun e : S → ℕ => ∏ i : S, a i ^ e i)
      _ = ∏ i : S, (1 - a i)⁻¹ := tsum_pi_pow (fun i : S => a i) (fun i => ha i) hn
      _ = ∏ i ∈ S, (1 - a i)⁻¹ := Finset.prod_coe_sort S (fun i => (1 - a i)⁻¹)
  exact hlim.congr' (Eventually.of_forall hfinite)

set_option maxHeartbeats 1000000 in
/-- The Dedekind zeta function is the product of the local factors at nonzero prime ideals. -/
theorem dedekindZeta_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) => (1 - (P.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  let a (P : PrimeIdeal K) : ℂ := (P.asIdeal.absNorm : ℂ) ^ (-s)
  have ha (P : PrimeIdeal K) : ‖a P‖ < 1 := by
    have h0 : P.asIdeal.absNorm ≠ 0 := (absNorm_eq_zero_iff.not.mpr P.ne_bot)
    have h1 : P.asIdeal.absNorm ≠ 1 := (absNorm_eq_one_iff.not.mpr P.isPrime.ne_top)
    have hgt : 1 < P.asIdeal.absNorm := by omega
    simp only [a, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hgt) (by linarith)
  obtain ⟨hn, hz⟩ := idealTerm_summable_and_tsum K hs
  have hterm (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : normPower K s I.val = idealTerm K s I.val := by
    have h0 : I.val.absNorm ≠ 0 := absNorm_eq_zero_iff.not.mpr I.2
    change (I.val.absNorm : ℂ) ^ (-s) = LSeries.term 1 s I.val.absNorm
    simp [LSeries.term_of_ne_zero h0, Complex.cpow_neg, div_eq_mul_inv]
  have hsub := hn.subtype (fun I : Ideal (𝓞 K) => I ≠ ⊥)
  have hpow (e : PrimeIdeal K →₀ ℕ) :
      e.prod (fun P n => a P ^ n) = idealTerm K s (exponentsEquiv K e).val := by
    rw [← hterm (exponentsEquiv K e)]
    exact (normPower_idealOfExponents K s e).symm
  have hn' : Summable fun e : PrimeIdeal K →₀ ℕ => ‖e.prod (fun P n => a P ^ n)‖ := by
    have hh := (exponentsEquiv K).summable_iff.mpr hsub
    change Summable (fun e : PrimeIdeal K →₀ ℕ => ‖idealTerm K s (exponentsEquiv K e).val‖) at hh
    simpa only [← hpow] using hh
  have hsupp : Function.support (idealTerm K s) ⊆ {I : Ideal (𝓞 K) | I ≠ ⊥} := by
    intro I hI h0
    exact hI (by simp [idealTerm, h0])
  have hs' : (∑' e : PrimeIdeal K →₀ ℕ, e.prod (fun P n => a P ^ n)) = dedekindZeta K s := by
    calc
      (∑' e : PrimeIdeal K →₀ ℕ, e.prod (fun P n => a P ^ n)) =
          ∑' e : PrimeIdeal K →₀ ℕ, idealTerm K s (exponentsEquiv K e).val := tsum_congr hpow
      _ = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealTerm K s I.val :=
        (exponentsEquiv K).tsum_eq (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => idealTerm K s I.val)
      _ = ∑' I : Ideal (𝓞 K), idealTerm K s I := tsum_subtype_eq_of_support_subset hsupp
      _ = dedekindZeta K s := hz
  exact hs' ▸ hasProd_finsupp a ha hn'

/-- The Dedekind zeta Euler product over rational primes for a Galois number field. -/
theorem dedekindZeta_hasProd_grouped [IsGalois ℚ K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : ℕ // p.Prime} => rationalEulerFactor K p.1 s) (dedekindZeta K s) :=
  hasProd_grouped K s _ (dedekindZeta_hasProd K hs)

/-- The rational-prime Euler product equals the Dedekind zeta function in `1 < s.re`. -/
theorem dedekindZeta_eq_tprod [IsGalois ℚ K] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = ∏' p : {p : ℕ // p.Prime}, rationalEulerFactor K p.1 s :=
  (dedekindZeta_hasProd_grouped K hs).tprod_eq.symm

end DedekindEulerProducts

#print axioms DedekindEulerProducts.dedekindZeta_eq_tprod
