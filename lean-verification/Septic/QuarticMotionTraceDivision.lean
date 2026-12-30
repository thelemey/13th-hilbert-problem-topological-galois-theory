import Septic.QuarticMotionTraceHom

/-! Записка 62. §9. Единственность деления на координату и проектор на постоянную часть. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem trace_move (i : Fin 3) (F : boundedAlgebra) (hw : w ∈ hole) :
    atPoint (slide z i w) (axisTrace i F) = atPoint z (axisTrace i F) := by
  refine tendsto_nhds_unique (axisTrace_spec i F (slide z i w)) ?_
  apply (axisTrace_spec i F z).congr'
  filter_upwards [near_hole] with v hv
  have he : slide (slide z i w) i v = slide z i v := by
    apply Subtype.ext
    rw [slide_val hv,slide_val hv,slide_val hw,update_idem]
  rw [he]

theorem trace_idem (i : Fin 3) (F : boundedAlgebra) :
    axisTrace i (axisTrace i F) = axisTrace i F := by
  apply (axisTrace_spec i (axisTrace i F)).unique
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [near_hole] with w hw
  exact (trace_move i F hw).symm

theorem axis_cancel (he : axisX i * F = axisX i * G) : F = G := by
  apply bounded_ext
  intro z
  have h := congrArg (atPoint z) he
  rw [map_mul,map_mul] at h
  have hn : atPoint z (axisX i) ≠ 0 := (z.property i).1
  change atPoint z F = atPoint z G
  exact mul_left_cancel₀ hn h

noncomputable def axisDelta (i : Fin 3) (F : boundedAlgebra) : boundedAlgebra :=
  (trace_exists i F).choose_spec.2.choose

theorem trace_expansion (i : Fin 3) (F : boundedAlgebra) :
    F = axisTrace i F + axisX i * axisDelta i F :=
  (trace_exists i F).choose_spec.2.choose_spec

theorem axis_mul_delta (i : Fin 3) (F : boundedAlgebra) :
    axisX i * axisDelta i F = F - axisTrace i F := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact (trace_expansion i F).symm

end Septic.QuarticMotion
