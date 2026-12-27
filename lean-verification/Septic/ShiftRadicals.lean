import Septic.RadicalConjugate
import Septic.ShiftProducts
import Septic.GenericShift

/-! Записка 47. Семь независимых квадратных классов с различными
простыми нулями. Две произвольные разметки корней сопряжены. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {x T : Label → M}
open Finset Polynomial

theorem shift_independent {p : M} (hp : Transcendental E p)
    {t : Label → E} (ht : Function.Injective t) :
    IndependentSquares (fun i => shiftFactor p (t i)) := by
  rintro s ⟨i,hi⟩ ⟨r,hr⟩
  let P := ∏ l ∈ s, (C (t l) - X)
  have hh : rootMultiplicity (t i) P = 1 := by
    unfold P
    rw [← mul_prod_erase s (fun l => C (t l)-X) hi]
    apply simple_linear
    simp only [eval_prod,eval_sub,eval_C,eval_X]
    exact prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr (ht.ne (mem_erase.mp hl).1)
  apply simple_odd hp hh r.property
  rw [show aeval p P = _ from shiftProduct_eval p t s,shiftProduct,hr,map_mul]
  rfl

theorem shift_conjugate [CharZero E] [IsAlgClosed M] {p : M} (hp : Transcendental E p)
    {t : Label → E} (ht : Function.Injective t)
    (hx : ∀ i, x i ^ 2 = algebraMap E M (t i) - p)
    (hy : ∀ i, T i ^ 2 = algebraMap E M (t i) - p) :
    ∃ σ : M ≃ₐ[E⟮p⟯] M, ∀ i, σ (x i) = T i :=
  radical_conjugate (shift_independent hp ht) hx hy

end Septic.Diagram
