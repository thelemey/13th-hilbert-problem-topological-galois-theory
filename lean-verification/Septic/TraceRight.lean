import Septic.RightChoice
import Septic.TraceRuled

/-! Записка 50. Переход от нуля следового инварианта к правой стрелке без извлечения квадратных корней. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter

theorem right_of_square {y : Label → M} (h : FreeCross k t)
    (ht : crossRank k t = 1) (hr : r ≠ 0) (hd : d ≠ 1)
    (hz : Function.Injective z) (hz' : 3 ≤ crossRank k z)
    (he : ∀ i, t i ^ 2 = r*z i) (hy : ∀ i, (1-d*y i)*z i = 1-y i) :
    RightChoice k y t d r ∧ Function.Injective y ∧ 3 ≤ crossRank k y := by
  have hh : RightChoice k y t d r := by
    refine ⟨hr,hd,ht,h,fun i => ?_⟩
    rw [squared,he,mul_left_comm,hy]
  have hp : ProjectivePair y z := by
    refine ⟨-1,1,-d,1,?_,fun i => ?_⟩
    · convert sub_ne_zero.mpr hd using 1
      ring
    linear_combination hy i
  exact ⟨hh,hp.symm.injective hz,hz'.trans_eq (hp.rank_eq k)⟩

variable [CharZero k] [IsAlgClosed k] [CharZero M]
    {E : Type} [Field E] [CharZero E] [Algebra k E] [Algebra E M] [IsScalarTower k E M]
    [IsGalois E M] {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M))

theorem trace_right (hp : PermutesSeven π x) (hi : Function.Injective x)
    (ht : Algebra.trdeg k E = 3) {i : Label} (σ : Label ↪ (E⟮x i⟯ →ₐ[E] M))
    (he : slots σ (rootAt E (x i)) = x) {z h : E⟮x i⟯} (hz : z ≠ 0)
    (hj : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (hh : h ∈ elementU k E z) (hn : h ≠ 0)
    (hI : 7*(h^2/z)-algebraMap E E⟮x i⟯ (Algebra.trace E E⟮x i⟯ (h^2/z)) = 0)
    {y : Label → M} (hd : d ≠ 1) (hy : ∀ j, (1-d*y j)*slots σ z j = 1-y j) :
    ∃ r, RightChoice k y (slots σ h) d r ∧ Function.Injective y ∧ 3 ≤ crossRank k y := by
  have h₁ := (trace_ruled π hp hi ht σ he hz hj hr hh hn hI).1
  obtain ⟨a,ha⟩ := (seven_trace_iff (degree_seven π hp hi i) (h^2/z)).mpr hI
  have ha' : a ≠ 0 := by
    intro he'
    apply div_ne_zero (pow_ne_zero 2 hn) hz
    rw [← ha,he',map_zero]
  have hs := (map_ne_zero_iff _ (algebraMap E M).injective).mpr ha'
  have hf (l) : slots σ h l ^ 2 = algebraMap E M a * slots σ z l := by
    rw [slots,slots,← map_pow,← (σ l).commutes,← map_mul,ha,div_mul_cancel₀ _ hz]
  have hu := (scale_square hs hj hf).1
  have hπ := slots_permute π hp σ he h
  exact ⟨_,right_of_square (free_cross (realizes_constants π hπ) hu) h₁ hs hd hj hr.ge hf hy⟩

end Septic.Descent
