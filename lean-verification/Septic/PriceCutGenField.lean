import Septic.CostOrbit
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 58. §3. Поле координат точки произвольной аффинной карты. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}

open scoped nonZeroDivisors

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 850000 in
theorem field_bound {A : Type} [CommRing A] [Algebra k A] (ht : Algebra.trdeg k A ≤ 1)
    (f : A →ₐ[k] M) :
    ∃ L : IntermediateField k M, Algebra.trdeg k L ≤ 1 ∧ ∀ a : A, f a ∈ L := by
  let B := f.range
  have hb : Algebra.trdeg k B ≤ 1 :=
    (trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans ht
  let K := FractionRing B
  letI : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K B⁰
  letI : FaithfulSMul B K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective B K)
  let i : K →ₐ[k] M := IsFractionRing.liftAlgHom (g:=B.val) Subtype.val_injective
  refine ⟨i.fieldRange,?_,fun a => ?_⟩
  · have hh := trdeg_add_eq k B (A:=K)
    rw [trdeg_eq_zero (R:=B),add_zero] at hh
    change Algebra.trdeg k i.range ≤ 1
    rw [← (AlgEquiv.ofInjectiveField i).trdeg_eq,← hh]
    exact hb
  let b : B := ⟨f a,⟨a,rfl⟩⟩
  refine ⟨algebraMap B K b,?_⟩
  change i (algebraMap B K b) = B.val b
  simp [i]

end CutGen

end Septic.Price
