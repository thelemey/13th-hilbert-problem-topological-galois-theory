import Septic.QuarticMotionTraceDivision

/-! Записка 62. §9. Правила вычисления разделённой разности. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem delta_add (i : Fin 3) (F G : boundedAlgebra) :
    axisDelta i (F + G) = axisDelta i F + axisDelta i G := by
  apply axis_cancel (i:=i)
  rw [mul_add,axis_mul_delta,axis_mul_delta,axis_mul_delta,map_add]
  exact add_sub_add_comm _ _ _ _

theorem delta_fixed (h : axisTrace i F = F) : axisDelta i F = 0 := by
  apply axis_cancel (i:=i)
  rw [axis_mul_delta,h,sub_self,mul_zero]

theorem delta_coordinate (i : Fin 3) (F : boundedAlgebra) :
    axisDelta i (axisX i * F) = F := by
  apply axis_cancel (i:=i)
  rw [axis_mul_delta,map_mul,trace_same,zero_mul,sub_zero]

theorem delta_scalar (h : axisTrace i F = F) (G : boundedAlgebra) :
    axisDelta i (F * G) = F * axisDelta i G := by
  apply axis_cancel (i:=i)
  rw [axis_mul_delta,map_mul,h,mul_left_comm (axisX i) F,axis_mul_delta,mul_sub]

theorem delta_product (i : Fin 3) (F G : boundedAlgebra) :
    axisDelta i (F * G) = axisTrace i F * axisDelta i G + axisDelta i F * G := by
  apply axis_cancel (i:=i)
  rw [axis_mul_delta,map_mul,mul_add,mul_left_comm (axisX i) (axisTrace i F),
    ← mul_assoc (axisX i),axis_mul_delta,axis_mul_delta]
  rw [mul_sub,sub_mul,add_comm,sub_add_sub_cancel]

end Septic.QuarticMotion
