import Septic.RadicalProducts

/-! Записка 43, §6. Степень поля радикалов равна 2 в степени
числа независимых квадратных классов. -/
namespace Septic
open Module IntermediateField Polynomial Finset
open scoped IntermediateField

variable {ι F M : Type} [Field F] [Field M] [Algebra F M] {a : ι → F} {x : ι → M}

theorem radical_simple {b : F} {u : M} (h : u^2 = algebraMap F M b) :
    FiniteDimensional F F⟮u⟯ ∧ finrank F F⟮u⟯ ≤ 2 := by
  have hm : (X^2-C b).Monic := monic_X_pow_sub_C b (by decide)
  have he : aeval u (X^2-C b) = 0 := by rw [map_sub,map_pow,aeval_X,aeval_C,h,sub_self]
  have hi : IsIntegral F u := ⟨_,hm,he⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hi,?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (natDegree_le_of_dvd (minpoly.dvd F _ he) hm.ne_zero).trans natDegree_X_pow_sub_C.le

theorem radical_bound_finset (hx : ∀ i, x i ^ 2 = algebraMap F M (a i)) (s : Finset ι) :
    FiniteDimensional F (adjoin F (x '' (s : Set ι))) ∧
      finrank F (adjoin F (x '' (s : Set ι))) ≤ 2^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [coe_empty,Set.image_empty,adjoin_empty,card_empty,pow_zero,IntermediateField.finrank_bot]
    exact ⟨(botEquiv F M).symm.toLinearEquiv.finiteDimensional,le_rfl⟩
  | @insert i s hi ih =>
    rw [coe_insert,Set.image_insert_eq,← Set.singleton_union,adjoin_union,card_insert_of_notMem hi,
      pow_succ',show adjoin F ({x i} : Set M) = F⟮x i⟯ from rfl]
    obtain ⟨h₁,h₂⟩ := radical_simple (hx i)
    obtain ⟨h₃,h₄⟩ := ih
    exact ⟨IntermediateField.finiteDimensional_sup _ _,
      (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul h₂ h₄)⟩

theorem radical_bound [Fintype ι] (hx : ∀ i, x i ^ 2 = algebraMap F M (a i)) :
    FiniteDimensional F (adjoin F (Set.range x)) ∧
      finrank F (adjoin F (Set.range x)) ≤ 2^Fintype.card ι := by
  have he := radical_bound_finset hx univ
  rw [Finset.coe_univ,Set.image_univ,card_univ] at he
  exact he

theorem radical_degree [CharZero F] [Fintype ι] (h : IndependentSquares a)
    (hx : ∀ i, x i ^ 2 = algebraMap F M (a i)) :
    finrank F (adjoin F (Set.range x)) = 2^Fintype.card ι := by
  let L := adjoin F (Set.range x)
  obtain ⟨hf,hu⟩ := radical_bound hx
  let y (i : ι) : L := ⟨x i,subset_adjoin F _ (Set.mem_range_self i)⟩
  apply le_antisymm hu
  exact radical_finrank_lower h (x := y) (fun i => Subtype.ext (hx i))

end Septic
