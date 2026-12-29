import Septic.HasseReduction
import Septic.NinetyLocal
import Septic.NinetyLeading

/-! Записка 55. §4. Рациональная функция от t без конечных полюсов является многочленом. Нуль над 0 и оценка над бесконечностью ограничивают носитель. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius Ninety
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {a : k} {D : ℕ}

theorem supported_at_infinity (hv : 1 < w.val t) (P : k[X])
    (hu : Value w (aeval t P/t^D) 0) : ∀ i ∈ P.support, i < D := by
  intro i hi
  by_contra! hh
  have hd := hh.trans (le_natDegree_of_mem_supp i hi)
  have he : Value w (aeval t P/t^P.natDegree) 0 := by
    rcases hd.eq_or_lt with he|hl
    · rwa [← he]
    have hn : t ≠ 0 := by rintro rfl;simp at hv
    have hu' := vmul hu (power_ratio hv hl)
    rw [show aeval t P/t^D * (t^D/t^P.natDegree) = aeval t P/t^P.natDegree by field_simp,
      zero_mul] at hu'
    exact hu'
  have hz := Ninety.unique (leading_value hv P _ le_rfl) he
  rw [coeff_natDegree,leadingCoeff_eq_zero] at hz
  simp [hz] at hi

variable [IsAlgClosed k] [CharP M 17] (h : CurveField k M) (ht : Transcendental k t)
include h ht

theorem regular_rational (hx : x ∈ k⟮t⟯)
    (hf : ∀ (w : Place k M) (a : k), Value w t a → 0 ≤ placeOrder w.val x) :
    ∃ P : k[X], aeval t P = x := by
  by_cases hn : x = 0
  · exact ⟨0,by rw [hn,map_zero]⟩
  obtain ⟨P,Q,he⟩ := (mem_adjoin_simple_iff k x).mp hx
  have hne := div_ne_zero_iff.mp (he.symm ▸ hn : aeval t P / aeval t Q ≠ 0)
  have hp : P ≠ 0 := fun h₀ => hne.1 (by rw [h₀,map_zero])
  have hq : Q ≠ 0 := fun h₀ => hne.2 (by rw [h₀,map_zero])
  have hd : Q ∣ P := by
    rw [Splits.dvd_iff_roots_le_roots (IsAlgClosed.splits Q) hq hp,Multiset.le_iff_count]
    intro a
    obtain ⟨w,hv⟩ := place_exists h ht a
    have ht' : t - algebraMap k M a ≠ 0 := sub_ne_zero.mpr fun hh =>
      ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) a)
    have hl := hf w a hv
    rw [he,order_div w.val hne.1 hne.2,eval_order hv ht' _ hp,eval_order hv ht' _ hq,
      sub_nonneg] at hl
    rw [count_roots,count_roots]
    exact Int.ofNat_le.mp (le_of_mul_le_mul_right hl ((order_pos _ ht').mpr (value_iff.mp hv)))
  obtain ⟨R,rfl⟩ := hd
  refine ⟨R,?_⟩
  rw [he,map_mul,mul_div_cancel_left₀ _ hne.2]

theorem supported_rational (hx : x ∈ k⟮t⟯)
    (hf : ∀ (w : Place k M) (a : k), Value w t a → 0 ≤ placeOrder w.val x)
    (hz : ∀ w : Place k M, Value w t 0 → Value w x 0)
    (hi : ∀ w : Place k M, 1 < w.val t → Value w (x/t^D) 0) :
    ∃ P : k[X], aeval t P = x ∧ P.support ⊆ Ico 1 D := by
  obtain ⟨P,hP⟩ := regular_rational h ht hx hf
  obtain ⟨w,hw⟩ := place_exists h ht 0
  obtain ⟨v,hv,ht'⟩ := pole_exists h ht
  have hp := poly_value hw P
  rw [hP,← coeff_zero_eq_eval_zero] at hp
  have hh := Ninety.unique hp (hz w hw)
  refine ⟨P,hP,fun i hi' => mem_Ico.mpr ⟨?_,supported_at_infinity (w:=⟨v,hv⟩) ht' P
    (by rw [hP];exact hi _ ht') i hi'⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr fun he => mem_support_iff.mp hi' (he.symm ▸ hh)

end Septic.HasseWitt
