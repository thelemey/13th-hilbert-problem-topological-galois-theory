import Septic.QuarticMotionTaylorCenter

/-! Записка 62. §9. Коэффициент первой степени как предел разделённой разности. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

theorem taylor_slope {g : ℂ → ℂ} {c : ℂ}
    (he : ∀ z, atPoint z F = g (z.val i)) (ht : HasDerivAt g c 0) (z : punctured) :
    coeff (Finsupp.single i 1) (taylorMap z F) = c := by
  have hh := trace_of_limit he (ht.continuousAt.continuousWithinAt (s:={0}ᶜ)).tendsto
  have hd (w : punctured) : atPoint w (axisDelta i F) = slope g 0 (w.val i) := by
    rw [slope_def_field,sub_zero,eq_div_iff (w.property i).1,mul_comm]
    change atPoint w (axisX i) * _ = _
    rw [← map_mul,axis_mul_delta,map_sub,hh,he,AlgHom.commutes]
    rfl
  have hv := trace_of_limit hd (hasDerivAt_iff_tendsto_slope.mp ht)
  conv_lhs => rw [trace_expansion i F]
  rw [map_add,map_mul,taylor_variable,hh,AlgHom.commutes,← c_eq_algebraMap,map_add,
    coeff_C,if_neg (Finsupp.single_ne_zero.mpr one_ne_zero),zero_add,X,
    coeff_monomial_mul,if_pos le_rfl,one_mul,tsub_self,
    trace_coefficient z (axisDelta i F) (i:=i) (by simp),hv,AlgHom.commutes,
    ← c_eq_algebraMap,coeff_zero_C]

end Septic.QuarticMotion
