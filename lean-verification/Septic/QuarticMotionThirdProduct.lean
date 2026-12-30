import Septic.QuarticMotionThirdCharacter
import Septic.QuarticMotionClassSums

/-! Записка 62. §6. След произвольной перестановки из длин её циклов. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

theorem third_mul (k : Type) [Field k] (p q : Perm Label) :
    thirdAction k (p*q) = thirdAction k q * thirdAction k p := by
  have he : Ninety.Hodge.permute k (p*q) =
      (Ninety.Hodge.permute k q).comp (Ninety.Hodge.permute k p) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [thirdAction,he,exteriorPower.map_comp]
  rfl

theorem third_one (k : Type) [Field k] : thirdAction k 1 = 1 := by
  have he : Ninety.Hodge.permute k 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [thirdAction,he,exteriorPower.map_id]
  rfl

theorem third_conj (k : Type) [Field k] {g h : Perm Label} (hc : IsConj g h) :
    LinearMap.trace k _ (thirdAction k g) = LinearMap.trace k _ (thirdAction k h) := by
  obtain ⟨p,rfl⟩ := isConj_iff.mp hc
  rw [third_mul,LinearMap.trace_mul_comm,← third_mul,inv_mul_cancel_left]

def multiplicities (p : Perm Label) : CycleRow :=
  (7 - p.cycleType.sum,p.cycleType.count 2,p.cycleType.count 3,p.cycleType.count 4,
    p.cycleType.count 5,p.cycleType.count 6,p.cycleType.count 7)

theorem third_class (p : Perm Label) :
    ∃ i, IsConj (classPerm i) p ∧ multiplicities p = classRow i := by
  obtain ⟨i,hi⟩ := some_class p
  refine ⟨i,hi,?_⟩
  have hh := Equiv.Perm.isConj_iff_cycleType_eq.mp hi
  rw [multiplicities,← hh,representative_type,class_multiplicities]

theorem third_product [CharZero k] (p : Perm Label) :
    ∃ Q : Polynomial ℤ, cycleProduct (multiplicities p) = (1 + Polynomial.X) * Q ∧
      LinearMap.trace k _ (thirdAction k p) = (Q.coeff 3 : k) := by
  obtain ⟨i,hi,he⟩ := third_class p
  have ht := (cycle_rows_iff (classRow i)).mp (List.get_mem cycleRows i)
  obtain ⟨Q,hq,hc⟩ := third_coefficient _ ht
  rw [he,← third_conj k hi,third_character,third_table]
  exact ⟨Q,hq,by rw [hc]⟩

end Septic.QuarticMotion
