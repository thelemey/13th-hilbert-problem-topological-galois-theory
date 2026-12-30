import Septic.QuarticMotionThirdProduct

/-! Записка 62. §6. Норма характера для действия на внешней степени стандартного представления. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

theorem exterior_norm (k : Type) [Field k] [CharZero k] :
    (∑ p : Perm Label, LinearMap.trace k _ (thirdAction k p) *
      LinearMap.trace k _ (thirdAction k p⁻¹)) = (Fintype.card (Perm Label) : k) := by
  have hh (p : Perm Label) : LinearMap.trace k _ (thirdAction k p⁻¹) =
      LinearMap.trace k _ (thirdAction k p) :=
    third_conj k (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv p))
  simp only [hh,← sq]
  rw [sum_classes _ (fun g h hc => congrArg (· ^ 2) (third_conj k hc))]
  have he : Fintype.card (Perm Label) = 5040 := by
    rw [Fintype.card_perm,Fintype.card_fin]; decide
  simp only [third_character,third_table,he]
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
    Nat.cast_ofNat] using congrArg (Int.cast (R:=k)) class_norm_value

end Septic.QuarticMotion
