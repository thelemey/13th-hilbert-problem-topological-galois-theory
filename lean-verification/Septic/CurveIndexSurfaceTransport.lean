import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Записка 04. §7. Вложение, переносящее кортеж с заданным идеалом соотношений. -/
namespace Septic.CurveIndex
open IntermediateField MvPolynomial
open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
variable {k M N A B ι : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem factor_by_relations (f : A →ₐ[k] B) (g : A →ₐ[k] M)
    (hs : Function.Surjective f) (he : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ h : B →ₐ[k] M, Function.Injective h ∧ ∀ a, h (f a) = g a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  let u := Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha => (he a).mp ha)
  let h := u.comp e.symm.toAlgHom
  have hh (a) : h (f a) = g a := by
    change u (e.symm (e (Ideal.Quotient.mk _ a))) = g a
    rw [AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨h,(injective_iff_map_eq_zero _).mpr ?_,hh⟩
  intro b hb
  obtain ⟨a,rfl⟩ := hs b
  rw [hh] at hb
  exact (he a).mpr hb

theorem transfer_tuple {x : ι → M} {y : ι → N}
    (h : ∀ p : MvPolynomial ι k, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ f : adjoin k (Set.range x) →ₐ[k] N,
      ∀ i (a : adjoin k (Set.range x)), a.val = x i → f a = y i := by
  let D := Algebra.adjoin k (Set.range x)
  have he : D = (aeval x : MvPolynomial ι k →ₐ[k] M).range :=
    Algebra.adjoin_range_eq_range_aeval k x
  let u : MvPolynomial ι k →ₐ[k] D := (aeval x).codRestrict D
    (fun p => by rw [he];exact ⟨p,rfl⟩)
  have hs : Function.Surjective u := by
    intro b
    obtain ⟨a,ha⟩ := show b.val ∈ (aeval x : MvPolynomial ι k →ₐ[k] M).range from he ▸ b.property
    exact ⟨a,Subtype.ext ha⟩
  have hu (p) : u p = 0 ↔ aeval y p = 0 :=
    (Subtype.ext_iff.trans (h p))
  obtain ⟨f,hi,hf⟩ := factor_by_relations u (aeval y) hs hu
  let L := adjoin k (Set.range x)
  refine ⟨IsFractionRing.liftAlgHom hi,fun i a ha => ?_⟩
  have hx : a = algebraMap D L (u (X i)) :=
    Subtype.ext (ha.trans (aeval_X x i).symm)
  rw [hx,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact (hf (X i)).trans (aeval_X _ _)

end Septic.CurveIndex
