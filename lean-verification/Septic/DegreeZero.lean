import Septic.CurveSupport

/-! Записка 49, §7. Дивизоры степени нуль на всех местах кривой и фактор по главным дивизорам. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {S T : Finset (Valuation M ℤᵐ⁰)} {f : Valuation M ℤᵐ⁰ → ℤ}

structure Support (F : Type) [Field F] [Algebra F M] (f : Valuation M ℤᵐ⁰ → ℤ)
    (S : Finset (Valuation M ℤᵐ⁰)) : Prop where
  valid : ∀ v ∈ S, CurvePlace F v
  cover : ∀ v, f v ≠ 0 → v ∈ S

theorem Support.sum (hs : Support F f S) (ht : Support F f T) :
    ∑ v ∈ S, f v = ∑ v ∈ T, f v := by
  have hh (A : Finset (Valuation M ℤᵐ⁰)) (ha : Support F f A) (hl : A ⊆ S ∪ T) :
      ∑ v ∈ A, f v = ∑ v ∈ S ∪ T, f v :=
    sum_subset hl fun v _ hn => not_ne_iff.mp (mt (ha.cover v) hn)
  exact (hh S hs subset_union_left).trans (hh T ht subset_union_right).symm

def zeroCycles (F M : Type) [Field F] [Field M] [Algebra F M] :
    AddSubgroup (Valuation M ℤᵐ⁰ → ℤ) where
  carrier := {f | ∃ S, Support F f S ∧ ∑ v ∈ S, f v = 0}
  zero_mem' := ⟨∅,⟨by simp,by simp⟩,sum_empty⟩
  add_mem' := by
    rintro f g ⟨S,hS,hs⟩ ⟨T,hT,ht⟩
    have hu (v) (hv : v ∈ S ∪ T) := (mem_union.mp hv).elim (hS.valid v) (hT.valid v)
    have hf : Support F f (S ∪ T) := ⟨hu,fun v h => mem_union_left _ (hS.cover v h)⟩
    have hg : Support F g (S ∪ T) := ⟨hu,fun v h => mem_union_right _ (hT.cover v h)⟩
    refine ⟨S ∪ T,⟨hu,?_⟩,?_⟩
    · intro v hv
      by_contra hn
      exact hv (by rw [Pi.add_apply,not_ne_iff.mp (mt (hf.cover v) hn),
        not_ne_iff.mp (mt (hg.cover v) hn),zero_add])
    simp only [Pi.add_apply,sum_add_distrib,hf.sum hS,hg.sum hT,hs,ht,zero_add]
  neg_mem' := by
    rintro f ⟨S,hS,hs⟩
    exact ⟨S,⟨hS.valid,fun v hv => hS.cover v (neg_ne_zero.mp hv)⟩,by
      simp only [Pi.neg_apply,sum_neg_distrib,hs,neg_zero]⟩

abbrev Div0 (F M : Type) [Field F] [Field M] [Algebra F M] := ↥(zeroCycles F M)

theorem valid (Z : Div0 F M) (hz : Z.val v ≠ 0) : CurvePlace F v := by
  obtain ⟨_,hs,_⟩ := Z.property
  exact hs.valid v (hs.cover v hz)

theorem total (Z : Div0 F M) (hs : Support F Z.val S) : ∑ v ∈ S, Z.val v = 0 := by
  obtain ⟨_,ht,he⟩ := Z.property
  exact (hs.sum ht).trans he

def principal (F M : Type) [Field F] [Field M] [Algebra F M] : AddSubgroup (Div0 F M) where
  carrier := {Z | ∃ x : M, x ≠ 0 ∧ ∀ v, CurvePlace F v → Z.val v = placeOrder v x}
  zero_mem' := ⟨1,one_ne_zero,fun v _ => (order_of_unit _ (map_one v)).symm⟩
  add_mem' := by
    rintro X Y ⟨x,hx,he⟩ ⟨y,hy,hg⟩
    refine ⟨x*y,mul_ne_zero hx hy,fun v hv => ?_⟩
    change X.val v + Y.val v = _
    rw [he v hv,hg v hv,order_mul _ hx hy]
  neg_mem' := by
    rintro X ⟨x,hx,he⟩
    refine ⟨x⁻¹,inv_ne_zero hx,fun v hv => ?_⟩
    change -X.val v = _
    rw [he v hv,inv_order]

abbrev Pic0 (F M : Type) [Field F] [Field M] [Algebra F M] :=
  Div0 F M ⧸ principal F M

end Septic.Pic
