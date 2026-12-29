import Septic.HasseTriangles
import Septic.HasseCycleFormula

/-! Записка 55. §5. Целочисленная матрица перестановки на гиперплоскости и её след. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

def diff (i : Fin 6) (a : Label) : ℤ :=
  (if a = i.succ then 1 else 0) - (if a = 0 then 1 else 0)

def rep (g : Perm Label) (i j : Fin 6) := diff j (g i.succ)

theorem diff_expand (x : Label → ℤ) (hx : ∑ i, x i = 0) (a : Label) :
    ∑ i : Fin 6, diff i a * x i.succ = x a := by
  refine Fin.cases ?_ (fun b => ?_) a
  · rw [Fin.sum_univ_succ] at hx
    simp [diff,fun i : Fin 6 => (Fin.succ_ne_zero i).symm]
    omega
  · simp [diff,ite_mul]

theorem rep_square (g : Perm Label) (i j : Fin 6) :
    ∑ l, rep g i l * rep g l j = rep (g^2) i j := by
  have he : ∑ a, diff j (g a) = 0 := by
    rw [Equiv.sum_comp g (diff j)]
    simp [diff,sum_sub_distrib]
  rw [pow_two]
  exact diff_expand (fun a => diff j (g a)) he (g i.succ)

theorem rep_trace (g : Perm Label) :
    ∑ i, rep g i i = Cycles.countFixed g 1 - 1 := by
  have hs : ∑ i, (if g i = 0 then (1:ℤ) else 0) = 1 :=
    (Equiv.sum_comp g (fun i => if i = 0 then (1:ℤ) else 0)).trans (by simp)
  rw [Fin.sum_univ_succ] at hs
  simp only [rep,diff,sum_sub_distrib,Cycles.countFixed,pow_one]
  rw [Fin.sum_univ_succ (n:=6)]
  omega

theorem rep_square_trace (g : Perm Label) :
    ∑ i, ∑ j, rep g i j * rep g j i = Cycles.countFixed g 2 - 1 := by
  simp only [rep_square,rep_trace,Cycles.countFixed,pow_one]

def diagMinor (g : Perm Label) (i j : Fin 6) :=
  rep g i i * rep g j j - rep g i j * rep g j i

theorem diag_sum (g : Perm Label) :
    ∑ i, ∑ j, diagMinor g i j = (Cycles.countFixed g 1 - 1)^2 - Cycles.countFixed g 2 + 1 := by
  simp only [diagMinor,sum_sub_distrib,← mul_sum,← sum_mul]
  rw [rep_square_trace,rep_trace]
  ring


end Wedges

end Septic.HasseWitt
