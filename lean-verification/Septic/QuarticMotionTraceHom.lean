import Septic.QuarticMotionTraceLimit

/-! Записка 62. §9. Взятие предела по координате есть гомоморфизм комплексных алгебр. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem IsTrace.unique (h : IsTrace i F G) (h' : IsTrace i F H) : G = H :=
  bounded_ext fun z => tendsto_nhds_unique (h z) (h' z)

noncomputable def axisTrace (i : Fin 3) : boundedAlgebra →ₐ[ℂ] boundedAlgebra where
  toFun F := (trace_exists i F).choose
  map_zero' := (trace_exists i 0).choose_spec.1.unique fun z => by
    simp only [map_zero]
    exact tendsto_const_nhds
  map_one' := (trace_exists i 1).choose_spec.1.unique fun z => by
    simp only [map_one]
    exact tendsto_const_nhds
  map_add' F G := (trace_exists i (F+G)).choose_spec.1.unique fun z => by
    simp only [map_add]
    exact ((trace_exists i F).choose_spec.1 z).add ((trace_exists i G).choose_spec.1 z)
  map_mul' F G := (trace_exists i (F*G)).choose_spec.1.unique fun z => by
    simp only [map_mul]
    exact ((trace_exists i F).choose_spec.1 z).mul ((trace_exists i G).choose_spec.1 z)
  commutes' c := (trace_exists i _).choose_spec.1.unique fun z => by
    simp only [AlgHom.commutes]
    exact tendsto_const_nhds

theorem axisTrace_spec (i : Fin 3) (F : boundedAlgebra) : IsTrace i F (axisTrace i F) :=
  (trace_exists i F).choose_spec.1

theorem trace_same (i : Fin 3) : axisTrace i (axisX i) = 0 := by
  apply (axisTrace_spec _ _).unique
  intro z
  rw [map_zero]
  apply (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).congr'
  filter_upwards [near_hole] with w hw
  change w = (slide z i w).val i
  rw [slide_val hw,update_self]

theorem trace_other (h : j ≠ i) : axisTrace i (axisX j) = axisX j := by
  apply (axisTrace_spec _ _).unique
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [near_hole] with w hw
  change z.val j = (slide z i w).val j
  rw [slide_val hw,update_of_ne h]

end Septic.QuarticMotion
