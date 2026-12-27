import Septic.SpecializeIndependent
import Septic.CriticalAlgebraic

/-! Записка 44, §9. В пределе q = p сама конфигурация сливается.
У двойных отношений предварительно сокращаем общий множитель,
после чего остаётся исходная конфигурация. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {p q z : Ω} {x : Label → Ω}

theorem moving_limit_one {r : Resid V} (hr : Reduces V (z-p) r) (hn : r ≠ 0)
    (hz : Reduces V (q-p) 0) : Reduces V (moving p q z) 1 := by
  have he := hr.sub hz
  rw [sub_sub_sub_cancel_right,sub_zero] at he
  simpa only [moving,div_self hn] using hr.div he hn

theorem critical_limit [CharZero (Resid V)] (hne : p-q ≠ 0) (hd : ∀ i, x i-q ≠ 0)
    (hm : ∀ i, Reduces V (moving p q (x i)) 1)
    {i : Label} {r : Resid V} (hr : Reduces V (normalized x i) r) :
    Reduces V (normalized (criticalImage p q x) i) r := by
  let y := moving p q ∘ x
  have he : normalized y i = normalized x i := by
    have hu : (1:Ω)*(-q)-(-p)*1 ≠ 0 := by convert hne using 1; ring
    have hv : moving p q = fractional 1 (-p) 1 (-q) := by
      funext a
      simp [moving,fractional,sub_eq_add_neg]
    unfold y
    rw [hv]
    exact cross_fractional hu (by simpa [sub_eq_add_neg] using hd) i 0 1 2
  have hs (a b : Label) : Reduces V (y a + y b) 2 := by
    simpa only [one_add_one_eq_two] using (hm a).add (hm b)
  have hc := ((hs i 0).mul (hs 1 2)).div ((hs i 2).mul (hs 1 0))
    (mul_ne_zero two_ne_zero two_ne_zero)
  rw [div_self (mul_ne_zero two_ne_zero two_ne_zero)] at hc
  change Reduces V (cross (fun j => y j ^ 2) i 0 1 2) r
  rw [cross_square,show cross y i 0 1 2 = normalized x i from he]
  simpa only [mul_one] using hr.mul hc

end Septic
