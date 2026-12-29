import Septic.PlaceClass

/-! Записка 49, §7. Порождаемость группы классов разностями мест с фиксированным началом. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}

theorem span_pairs (Z : Div0 F M) (o : Place F M) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Place F M),
      Z = ∑ i, Z.val (a i).val • pairDiv (a i) o := by
  obtain ⟨S,hS,he⟩ := Z.property
  let a : S → Place F M := fun i => ⟨i.val,hS.valid i.val i.property⟩
  refine ⟨S,inferInstance,a,?_⟩
  apply Subtype.ext
  change Z.val = (zeroCycles F M).subtype _
  rw [map_sum]
  funext v
  rw [sum_apply]
  have hh (i : S) : (zeroCycles F M).subtype (Z.val (a i).val • pairDiv (a i) o) v =
      Z.val i.val * ((if v = i.val then 1 else 0) - atom o v) := by
    rw [map_zsmul,Pi.smul_apply,smul_eq_mul]
    rfl
  simp only [hh,mul_sub,sum_sub_distrib,← sum_mul]
  have hz : ∑ i : S, Z.val i.val = 0 := (sum_attach S Z.val).trans he
  rw [hz,zero_mul,sub_zero]
  have hu := sum_attach S (fun w => Z.val w * (if v = w then (1:ℤ) else 0))
  rw [← attach_eq_univ,hu]
  by_cases hv : v ∈ S
  · simp [hv]
  simp [hv,not_ne_iff.mp (mt (hS.cover v) hv)]

theorem pic_range {A : Type} [AddCommGroup A] (g : A →+ Pic0 F M)
    (o : Place F M) (hg : ∀ a : Place F M, pairClass a o ∈ g.range) :
    Function.Surjective g := by
  intro z
  refine QuotientAddGroup.induction_on z ?_
  intro Z
  obtain ⟨ι,hi,a,he⟩ := span_pairs Z o
  letI := hi
  change QuotientAddGroup.mk' (principal F M) Z ∈ g.range
  rw [he,map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_zsmul]
  exact g.range.zsmul_mem (hg (a i)) _

end Septic.Pic
