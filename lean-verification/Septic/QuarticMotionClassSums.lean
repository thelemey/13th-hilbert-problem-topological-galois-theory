import Septic.QuarticMotionClassCard

/-! Записка 62. §6. Вычисление центральных сумм без перебора 5040 матриц. -/
namespace Septic.QuarticMotion
open Finset Equiv Equiv.Perm
open scoped Nat

theorem in_class {i : Fin 15} {g : Perm (Fin 7)} :
    g ∈ classFiber i ↔ IsConj (classPerm i) g := by
  rw [classFiber,mem_filter,isConj_iff_cycleType_eq,representative_type,
    and_iff_right (mem_univ _),eq_comm]

theorem some_class (g : Perm (Fin 7)) : ∃ i, IsConj (classPerm i) g := by
  have hh : g ∈ univ.biUnion classFiber := all_classes.symm ▸ mem_univ g
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
  exact ⟨i,in_class.mp hi⟩

theorem sum_classes {k : Type} [CommRing k] (f : Perm (Fin 7) → k)
    (hf : ∀ g h, IsConj g h → f g = f h) :
    ∑ g, f g = ∑ i, (classSize i : k) * f (classPerm i) := by
  rw [← all_classes,sum_biUnion disjoint_classes]
  apply sum_congr rfl
  intro i _
  rw [← class_card,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun g hg => (hf _ _ (in_class.mp hg)).symm)

set_option synthInstance.maxSize 512 in
theorem class_multiplicities : ∀ i : Fin 15, classRow i =
    (7 - (classType i).sum,(classType i).count 2,(classType i).count 3,
      (classType i).count 4,(classType i).count 5,(classType i).count 6,
      (classType i).count 7) := by decide +kernel

theorem class_norm_value :
    (∑ i, (classSize i : ℤ) * thirdValue (classRow i)^2) = 5040 := by decide +kernel

end Septic.QuarticMotion
