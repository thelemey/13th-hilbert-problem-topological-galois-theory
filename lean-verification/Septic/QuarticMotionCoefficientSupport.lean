import Septic.QuarticMotionSliceCoefficient

/-! Записка 62. §9. После извлечения коэффициента зависимость от выбранной координаты исчезает. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

def DependsOn (s : Set (Fin 3)) (F : boundedAlgebra) : Prop :=
  ∀ z z' : punctured, (∀ j ∈ s, z.val j = z'.val j) → atPoint z F = atPoint z' F

theorem DependsOn.drop {s : Set (Fin 3)} (h : DependsOn (insert i s) F) :
    DependsOn s (axisTrace i F) := by
  intro z z' he
  apply tendsto_nhds_unique (axisTrace_spec i F z)
  apply (axisTrace_spec i F z').congr'
  filter_upwards [near_hole] with w hw
  apply h
  intro j hj
  rw [slide_val hw,slide_val hw]
  by_cases hn : j = i
  · subst j
    rw [update_self,update_self]
  rw [update_of_ne hn,update_of_ne hn]
  exact (he _ ((mem_insert_iff.mp hj).resolve_left hn)).symm

theorem DependsOn.delta {s : Set (Fin 3)} (h : DependsOn (insert i s) F) :
    DependsOn (insert i s) (axisDelta i F) := by
  intro z z' he
  have hn : atPoint z (axisX i) ≠ 0 := (z.property i).1
  have hx : atPoint z (axisX i) = atPoint z' (axisX i) := he i (mem_insert _ _)
  apply mul_left_cancel₀ hn
  conv_rhs => rw [hx]
  rw [← map_mul,← map_mul,axis_mul_delta,map_sub,map_sub,h z z' he,
    h.drop z z' (fun j hj => he j (mem_insert_of_mem _ hj))]

theorem DependsOn.coefficient {s : Set (Fin 3)} (h : DependsOn (insert i s) F) (n : ℕ) :
    DependsOn s (axisCoeff i n F) := by
  induction n generalizing F with
  | zero => exact h.drop
  | succ n ih => rw [axisCoeff]; exact ih h.delta

end Septic.QuarticMotion
