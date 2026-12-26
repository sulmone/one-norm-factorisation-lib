/-
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

noncomputable section

namespace QuotientKernel

variable {G G' : Type*} [Group G] [Group G']
  (r : G →* G') (I : Subgroup G) [(I.map r).Normal]

/-- The kernel after quotienting by the image of a subgroup is the join with the original kernel. -/
theorem ker_comp_quotient :
    ((QuotientGroup.mk' (I.map r)).comp r).ker = r.ker ⊔ I := by
  ext g
  change (QuotientGroup.mk' (I.map r) (r g) = 1) ↔ g ∈ r.ker ⊔ I
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    have hk : g * i⁻¹ ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← he, mul_inv_cancel]
    have hk' : g * i⁻¹ ∈ r.ker ⊔ I :=
      (show r.ker ≤ r.ker ⊔ I from le_sup_left) hk
    have hi' : i ∈ r.ker ⊔ I := (show I ≤ r.ker ⊔ I from le_sup_right) hi
    have h := (r.ker ⊔ I).mul_mem hk' hi'
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
  · intro hg
    change g ∈ (I.map r).comap r
    have hker : r.ker ≤ (I.map r).comap r := by
      intro x hx
      exact ⟨1, I.one_mem, by simp [MonoidHom.mem_ker.mp hx]⟩
    have hI : I ≤ (I.map r).comap r := fun x hx => ⟨x, hx, rfl⟩
    exact (sup_le hker hI) hg

instance sup_ker_normal : (r.ker ⊔ I).Normal :=
  ker_comp_quotient r I ▸ inferInstanceAs (((QuotientGroup.mk' (I.map r)).comp r).ker.Normal)

/-- A surjective homomorphism identifies the quotient by this join with the quotient by the image. -/
def quotientEquiv (hr : Function.Surjective r) :
    G ⧸ (r.ker ⊔ I) ≃* G' ⧸ I.map r :=
  (QuotientGroup.quotientMulEquivOfEq (ker_comp_quotient r I).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' (I.map r)).comp r)
      ((QuotientGroup.mk'_surjective (I.map r)).comp hr))

/-- The quotient equivalence sends the class of a generator to the class of its image. -/
@[simp] theorem quotientEquiv_mk (hr : Function.Surjective r) (g : G) :
    quotientEquiv r I hr (QuotientGroup.mk' (r.ker ⊔ I) g) =
      QuotientGroup.mk' (I.map r) (r g) := rfl

/-- The order of a generator is preserved by the quotient equivalence. -/
theorem orderOf_quotient_mk (hr : Function.Surjective r) (g : G) :
    orderOf (QuotientGroup.mk' (r.ker ⊔ I) g) =
      orderOf (QuotientGroup.mk' (I.map r) (r g)) := by
  simpa only [quotientEquiv_mk] using
    ((quotientEquiv r I hr).orderOf_eq (QuotientGroup.mk' (r.ker ⊔ I) g)).symm

end QuotientKernel

#print axioms QuotientKernel.ker_comp_quotient
#print axioms QuotientKernel.quotientEquiv
