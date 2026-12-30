import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Adjoin.FG

/-! Записка 62. §9. Вложение координатного кольца в поле, порождённое теми же элементами. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M} {L : IntermediateField k M}
  {s : Set M}

noncomputable def toMarked (ha : ∀ a : A, (a : M) ∈ L) : A →+* L where
  toFun a := ⟨a,ha a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem marked_fractions (ha : ∀ a : A, (a : M) ∈ L)
    (hf : ∀ x : L, ∃ a b : A, (x : M) = (a : M) / (b : M)) :
    letI : Algebra A L := (toMarked ha).toAlgebra
    IsFractionRing A L ∧ IsScalarTower A L M := by
  letI : Algebra A L := (toMarked ha).toAlgebra
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    (fun a b h => Subtype.ext (congrArg (fun y : L => (y : M)) h))
  refine ⟨IsFractionRing.of_field A L ?_,IsScalarTower.of_algebraMap_eq fun _ => rfl⟩
  intro x
  obtain ⟨a,b,he⟩ := hf x
  exact ⟨a,b,Subtype.ext he⟩

theorem affine_fractions (hL : L = adjoin k s) :
    (∀ a : Algebra.adjoin k s, (a : M) ∈ L) ∧
    ∀ x : L, ∃ a b : Algebra.adjoin k s, (x : M) = (a : M) / (b : M) := by
  subst L
  refine ⟨?_,fun x => ?_⟩
  · intro a
    apply algebra_adjoin_le_adjoin
    exact a.property
  obtain ⟨a,ha,b,hb,he⟩ := mem_adjoin_iff_div.mp x.property
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

end Septic.QuarticMotion
