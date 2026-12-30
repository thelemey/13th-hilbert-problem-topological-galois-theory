import Septic.PriceKleinTrace
import Septic.PriceSimpleSix

/-! Записка 58. §7. Конкретный нормализатор и две подгруппы Клейна в A₆. -/
namespace Septic.Price
open Equiv Equiv.Perm
namespace SixElements
set_option maxHeartbeats 1000000

abbrev A := alternatingGroup (Fin 6)

def evenProduct (i j l r : Fin 6) (h : i ≠ j) (h' : l ≠ r) : A :=
  ⟨swap i j * swap l r,by
    rw [mem_alternatingGroup,map_mul,sign_swap h,sign_swap h',neg_mul_neg,one_mul]⟩

def a : A := evenProduct 0 1 1 2 (by decide) (by decide)
def b : A := evenProduct 3 4 4 5 (by decide) (by decide)
def t : A := evenProduct 0 3 1 4 (by decide) (by decide) *
  evenProduct 2 5 1 2 (by decide) (by decide)

theorem equations : a*t = t*b ∧ b*t = t*a^2 ∧ a ≠ 1 ∧ a*b = b*a ∧
    a^3 = 1 ∧ b^3 = 1 ∧ (a*b)^3 = 1 := by
  have hn : a ≠ 1 := fun h =>
    (by decide : a.val 0 ≠ 0) (congrArg (fun g : A => g.val 0) h)
  refine ⟨?_,?_,hn,?_,?_,?_,?_⟩ <;> apply Subtype.ext <;> apply Perm.ext <;> decide

theorem single : ∃ x y z, Rotates a x y z := by
  let x := evenProduct 0 1 2 3 (by decide) (by decide)
  let y := evenProduct 1 2 0 3 (by decide) (by decide)
  let z := evenProduct 2 0 1 3 (by decide) (by decide)
  have hn : x ≠ 1 := fun h =>
    (by decide : x.val 0 ≠ 0) (congrArg (fun g : A => g.val 0) h)
  refine ⟨x,y,z,hn,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply Subtype.ext <;> apply Perm.ext <;> decide

theorem double : ∃ x y z, Rotates (a*b) x y z := by
  let x := evenProduct 1 4 2 5 (by decide) (by decide)
  let y := evenProduct 2 5 0 3 (by decide) (by decide)
  let z := evenProduct 0 3 1 4 (by decide) (by decide)
  have hn : x ≠ 1 := fun h =>
    (by decide : x.val 1 ≠ 1) (congrArg (fun g : A => g.val 1) h)
  refine ⟨x,y,z,hn,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply Subtype.ext <;> apply Perm.ext <;> decide

end SixElements

end Septic.Price
