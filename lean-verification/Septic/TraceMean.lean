import Septic.Projector
import Septic.ConstantTrace
import Septic.PolynomialCriterion

/-! Записка 41, §11. Сумма семи сопряжённых совпадает со следом
из поля одной метки. Доказательство через след из общего поля. -/
namespace Septic
open Module IntermediateField

variable {E M : Type} [Field E] [Field M] [Algebra E M]
    [CharZero E] [IsGalois E M] [FiniteDimensional E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {y : Label → M} (hy : PermutesSeven ρ y)
    (A : IntermediateField E M) (ha : finrank E A = 7)
    {a : A} {i : Label} (hi : y i = (a : M))

include hy ha hi

theorem trace_seven : ∑ l, y l = algebraMap E M (Algebra.trace E A a) := by
  obtain ⟨s,hs⟩ : ∑ l, y l ∈ Set.range (algebraMap E M) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    rw [map_sum]
    simp only [hy g]
    exact Equiv.sum_comp g.val y
  have he (l : Label) : Algebra.trace E M (y l) =
      finrank A M • Algebra.trace E A a := by
    obtain ⟨g,hg⟩ := moveLabel i l
    rw [← hg,← hy g i,Algebra.trace_eq_of_algEquiv,hi,trace_tower_multiplier]
  have ht := congrArg (Algebra.trace E M) hs
  rw [Algebra.trace_algebraMap,map_sum,← finrank_mul_finrank E A M,ha] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,← mul_smul] at ht
  rw [nsmul_eq_mul,nsmul_eq_mul] at ht
  have hh : s = Algebra.trace E A a :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) finrank_pos.ne')) ht
  rw [← hh,hs]

theorem center_trace_formula (j : Label) :
    centerSeven y j = y j - algebraMap E M (Algebra.trace E A a / 7) := by
  rw [centerSeven,meanSeven,trace_seven ρ hy A ha hi,map_div₀,map_ofNat,div_eq_mul_inv,mul_comm]

end Septic
