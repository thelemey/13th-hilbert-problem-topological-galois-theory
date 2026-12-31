import Septic.CurveIndexArcTail
import Mathlib.Data.Fin.VecNotation

/-! Записка 04. §2, лемма 3. Кубика остаточных корней в центре слияния. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {q : Fin 4 → R}
    {w : Fin 3 → R} {f : R →+* R} {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)}

def remCubic (t z : R) : R :=
  z^3 + (3+t)*z^2 + (6+3*t+t^2)*z + (10+6*t+3*t^2+t^3)

theorem residual_eq (t z : R) :
    tailEquation ![1,1,1,t] z = remCubic t z := by
  simp [tailEquation,headD,headB,headA,headPair,Fin.sum_univ_succ,auxCubic,remCubic]
  ring

theorem residual_slope (t z : R) :
    auxSlope (headA ![1,1,1,t]) (headB ![1,1,1,t]) z =
      3*z^2 + 2*(3+t)*z + (6+3*t+t^2) := by
  simp [headB,headA,headPair,Fin.sum_univ_succ,auxSlope]
  ring

theorem residual_simple [IsDomain R] [CharZero R] {z : R} (h : remCubic 1 z = 0) :
    auxSlope (headA ![(1:R),1,1,1]) (headB ![1,1,1,1]) z ≠ 0 := by
  rw [residual_slope]
  intro hd
  unfold remCubic at h
  have he : z = -5 := by
    apply mul_left_cancel₀ (show (28:R) ≠ 0 by norm_num)
    linear_combination 9*h - (3*z+4)*hd
  subst z
  norm_num at h

end Septic.CurveIndex
