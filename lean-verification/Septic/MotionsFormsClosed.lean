import Septic.MotionsFormsFinite
import Mathlib.RingTheory.Ideal.GoingUp

/-! Записка 61. §6. Замкнутость образа конечного полиномиального отображения на геометрических точках. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}

omit [Fintype J] in
theorem lift_polynomial_point [IsAlgClosed k]
    (hf : Module.Finite (Algebra.adjoin k (Set.range H)) (MvPolynomial I k))
    {y : J → k} (hy : RingHom.ker (aeval (R:=k) H) ≤ RingHom.ker (aeval y)) :
    ∃ x : I → k, ∀ j, aeval x (H j) = y j := by
  let f := aeval (R:=k) H
  let A := f.range
  let L := RingHom.ker (aeval (R:=k) y)
  let P : Ideal A := L.map f.rangeRestrict
  haveI : L.IsPrime := RingHom.ker_isPrime _
  haveI : P.IsPrime := Ideal.map_isPrime_of_surjective f.rangeRestrict_surjective (by
    intro p hp
    apply hy
    exact RingHom.mem_ker.mpr (congrArg Subtype.val (RingHom.mem_ker.mp hp)))
  obtain ⟨T,ht,hPT⟩ := Ideal.exists_le_maximal P (Ideal.IsPrime.ne_top inferInstance)
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  letI : Algebra.IsIntegral A (MvPolynomial I k) := Algebra.IsIntegral.of_finite _ _
  have hk : RingHom.ker (algebraMap A (MvPolynomial I k)) ≤ T := by
    intro a ha
    have hz : a = 0 := Subtype.ext (RingHom.mem_ker.mp ha)
    rw [hz]; exact T.zero_mem
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral T hk
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hQ
  refine ⟨x,fun j => ?_⟩
  have hp : X j-C (y j) ∈ L := by
    rw [RingHom.mem_ker,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
  have hu := hPT (Ideal.mem_map_of_mem f.rangeRestrict hp)
  rw [← hq] at hu
  have hh : f (X j-C (y j)) ∈ vanishingIdeal k ({x} : Set (I → k)) := hu
  rw [mem_vanishingIdeal_singleton_iff] at hh
  simpa [f,sub_eq_zero] using hh

theorem finite_image [IsAlgClosed k]
    (h : ∀ x : I → k, (∀ j, aeval x (H j) = 0) → x = 0)
    (hd : ∀ j, 0 < d j) (hh : ∀ j, (H j).IsHomogeneous (d j)) (y : J → k) :
    (∃ x : I → k, ∀ j, aeval x (H j) = y j) ↔
      RingHom.ker (aeval (R:=k) H) ≤ RingHom.ker (aeval y) := by
  refine ⟨?_,lift_polynomial_point (forms_finite h hd hh)⟩
  rintro ⟨x,hx⟩
  have he : (aeval x).comp (aeval (R:=k) H) = aeval (R:=k) y := by
    ext j
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hx]
  intro P hp
  rw [RingHom.mem_ker,← he,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]

end Septic.Motions
