import Septic.ChartScale
import Septic.BranchFiber

/-! Записка 45, §§7–8. Разбиение 3+3 в отмеченной точке
даёт одну из двух гамильтоновых конфигураций с четырёхкратным значением. -/
namespace Septic
variable {M : Type} [Field M] [CharZero M] {p q s : M} {x t y : Label → M}
    {V : ValuationSubring M} [CharZero (Resid V)] {u : Label → Resid V} {v r : Resid V}

theorem balanced_chart {A : Finset Label} {j : Label} (hj : j ∈ A) (hn : u j ≠ v)
    (hp : Reduces V p v) (hq : Reduces V q v) (hr : r ≠ 0)
    (ht : ∀ i, Reduces V (t i) (u i)) (hi : Function.Injective u)
    (hw : ∀ i, Reduces V (y i*(t i-q)) (r*signedValue A u v i))
    (h : BranchFiber y t p q s)
    (hx : Hamilton x) (hx' : ∃ i, x i ≠ 0) (he : ProjectivePair x y) :
    Hamiltonian (repeated A u v) ∨ Hamiltonian (repeated Aᶜ u v) := by
  let w := y j*(t j-q)
  let c := chartScale p q (t j) w
  have hw' : Reduces V w (r*(u j-v)) := by simpa [signedValue,hj] using hw j
  have hc : Reduces V c r⁻¹ := reduces_scale hp hq (ht j) hw' hn hr
  have hc' := hc.ne_zero (inv_ne_zero hr)
  let z (i : Label) := c*y i
  have hg : ProjectivePair y z :=
    ⟨c,0,0,1,by simpa using hc',fun i => by simp [z]⟩
  have hz (i) : Reduces V (z i*(t i-q)) (signedValue A u v i) := by
    have hu := hc.mul (hw i)
    rw [inv_mul_cancel_left₀ hr,← mul_assoc] at hu
    exact hu
  refine corrected_alternative A hp hq (reduces_chart_error hp hq (ht j) hn) ht hi hz
    (sub_ne_zero.mpr h.distinct) ?_ hx hx' (he.trans hg)
  intro i
  apply chart_adjusted (h.seven_squares j) h.scale (h.left j) (h.right j)
  rw [h.square,moving,mul_assoc,div_mul_cancel₀ _ (h.right i)]

end Septic
