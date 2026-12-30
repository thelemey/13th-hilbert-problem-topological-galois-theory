import Septic.CurveIndexPencilDiscriminant
import Septic.CurveIndexTrinomialFactor
import Septic.SignedAction

/-! Записка 04. §§4, 7. Параметр знакового поднакрытия. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}

noncomputable def evenParameter (s : M) (z : Label → M) := delta z / s^3

theorem even_fixed {τ : A7 →* (M ≃ₐ[k] M)} (hs : ∀ g, τ g s = s)
    (hz : ∀ g i, τ g (z i) = z (g.val i)) : evenParameter s z ∈ fixedField τ.range := by
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨g,rfl⟩
  rw [evenParameter,map_div₀,map_pow,hs,map_delta_perm _ _ (hz g),delta_even z g.property]

variable [CharZero M] (m : PencilModel k j s z)
include m

theorem PencilModel.even_ne : evenParameter s z ≠ 0 :=
  div_ne_zero (delta_ne_zero m.inj) (pow_ne_zero _ m.ne)

theorem PencilModel.even_square :
    (evenParameter s z)^2 = algebraMap k M (discFactor j k) *
      (algebraMap k M (criticalParameter j k) - s) := by
  have hh : algebraMap k M (discFactor j k) = discFactor j M := by
    rcases m.shape with rfl|rfl <;> simp [discFactor,criticalMark,map_ofNat]
  have hc : algebraMap k M (criticalParameter j k) = criticalParameter j M := by
    rcases m.shape with rfl|rfl <;> simp [criticalParameter,map_ofNat]
  rw [evenParameter,div_pow,← pow_mul,pencil_discriminant m.shape m.roots,hh,hc,
    show 3*2 = 6 from rfl,mul_div_cancel_left₀ _ (pow_ne_zero _ m.ne)]

theorem PencilModel.even_order [CharZero k] (hv : CurvePlace k v) :
    2 * placeOrder v (evenParameter s z) =
      placeOrder v (algebraMap k M (criticalParameter j k) - s) := by
  have hh : algebraMap k M (criticalParameter j k) - s ≠ 0 :=
    sub_ne_zero.mpr fun he => m.trans (he ▸ isAlgebraic_algebraMap (A:=M) (criticalParameter j k))
  rw [← order_square v m.even_ne,m.even_square,
    order_mul _ ((map_ne_zero_iff _ (algebraMap k M).injective).mpr (discFactor_ne m.shape k)) hh,hv.constant_order,zero_add]

end Septic.CurveIndex
