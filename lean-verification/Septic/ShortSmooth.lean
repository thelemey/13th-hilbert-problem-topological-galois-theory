import Septic.GenusOneEquation
import Septic.RegularSpeed

/-! Записка 50. Уравнение кривой рода один не имеет кратного корня. Иначе возникает простой полюс. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
variable {A B : F}
open InvariantForm

def SmoothShort (A B : F) : Prop :=
  ∀ c : F, c^3 + A*c + B = 0 → 3*c^2 + A ≠ 0


theorem short_factor {c : F}
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B)
    (hx : x ≠ algebraMap F M c) (hc : c^3+A*c+B = 0) (hd : 3*c^2+A = 0) :
    (y/(x-algebraMap F M c))^2 = x-algebraMap F M (-2*c) := by
  let j := algebraMap F M
  have hh := congrArg j hc
  have hg := congrArg j hd
  simp only [j,map_add,map_zero,map_pow,map_mul,map_ofNat] at hh hg
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hx)),map_mul,map_neg,map_ofNat]
  linear_combination he + hh + (x-algebraMap F M c)*hg

theorem short_smooth [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hg : 0 < gapGenus F M)
    (hv : CurvePlace F v) (hp : SinglePole F v 2 x)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) : SmoothShort A B := by
  intro c hc hd
  let u := y/(x-algebraMap F M c)
  have hn : x ≠ algebraMap F M c := fun ht =>
    hp.transcendental hv (by decide) (ht.symm ▸ isAlgebraic_algebraMap c)
  have hu : u^2 = x-algebraMap F M (-2*c) := short_factor he hn hc hd
  have hs : SinglePole F v 2 (u^2) := hu.symm ▸ Pic.shift_pole (o := ⟨v,hv⟩) hp (by decide) _
  have hz : u ≠ 0 := by intro h';exact hs.1 (by rw [h'];norm_num)
  apply Pic.no_simple_pole h hg hv (x := u)
  refine ⟨hz,?_,fun w hw hn => ?_⟩
  · have hh := hs.2.1
    rw [order_square v hz] at hh
    omega
  have hh := hs.2.2 w hw hn
  rw [map_pow] at hh
  exact le_of_not_gt (fun hl => hh.not_gt (one_lt_pow₀ hl (by decide : (2:ℕ) ≠ 0)))

end Septic.Descent
