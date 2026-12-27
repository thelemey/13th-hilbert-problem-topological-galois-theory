import Septic.TensorDescent
import Mathlib.RingTheory.FiniteStability

/-! Записки 02, 39. Каждое промежуточное поле конечнопорождённого
расширения само конечно порождено. В частности, поле параметров имеет
аффинную модель конечного типа. Характеристика произвольна. -/
namespace Septic
open IntermediateField
open scoped TensorProduct IntermediateField

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem affine_model (h : (⊤ : IntermediateField k E).FG) :
    ∃ R : Subalgebra k E, Algebra.FiniteType k R ∧ IsFractionRing R E := by
  obtain ⟨s,hs,he⟩ := fg_def.mp h
  let R := Algebra.adjoin k s
  refine ⟨R,Algebra.FiniteType.adjoin_of_finite hs,?_⟩
  letI : FaithfulSMul R E :=
    (faithfulSMul_iff_algebraMap_injective R E).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ adjoin k s := by rw [he]; trivial
  obtain ⟨a,ha,b,hb,hz⟩ := mem_adjoin_iff_div.mp hz
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,hz⟩

theorem subfield_fg_of_model (R : Subalgebra k E) [Algebra.FiniteType k R]
    [IsFractionRing R E] (C : IntermediateField k E) : C.FG := by
  letI := Algebra.FiniteType.isNoetherianRing E (E ⊗[k] R)
  have he (x : C) : ∃ a b : R, (b : E) ≠ 0 ∧ (x : E) * (b : E) = a := by
    obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (A := R) (x : E)
    have hn : (b : E) ≠ 0 := fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext h)
    exact ⟨a,b,hn,(eq_div_iff hn).mp hx.symm⟩
  choose a b hb hx using he
  let f : C → E ⊗[k] R := fun x => (x : E) ⊗ₜ[k] b x - 1 ⊗ₜ[k] a x
  obtain ⟨s,hs,h⟩ := finite_relations f
  let D := adjoin k (Subtype.val '' s : Set E)
  have hd : D ≤ C := adjoin_le_iff.mpr (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  let I := RingHom.ker (tensorProjection R D)
  have hi (x : C) : f x ∈ I ↔ (x : E) ∈ D := relation_vanishes R D x _ _ (hb x) (hx x)
  have hD : C ≤ D := by
    intro x hxc
    apply (hi ⟨x,hxc⟩).mp
    apply h I
    intro z hz
    exact (hi z).mpr (subset_adjoin k _ ⟨z,hz,rfl⟩)
  rw [le_antisymm hD hd]
  exact fg_adjoin_of_finite (hs.image _)

theorem subfield_fg (h : (⊤ : IntermediateField k E).FG) (C : IntermediateField k E) :
    C.FG := by
  obtain ⟨R,hR,hf⟩ := affine_model h
  exact subfield_fg_of_model R C

theorem subfield_model (h : (⊤ : IntermediateField k E).FG) (C : IntermediateField k E) :
    ∃ R : Subalgebra k C, Algebra.FiniteType k R ∧ IsFractionRing R C :=
  affine_model (top_fg (subfield_fg h C))

end Septic
