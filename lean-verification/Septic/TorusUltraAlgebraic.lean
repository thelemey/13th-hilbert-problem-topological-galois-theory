import Septic.TorusUltraSubfield

/-! Записка 57. §5. Каждая алгебраическая зависимость над ультрапроизведением подполей выполняется почти всюду. -/
namespace Septic.Torus
open Filter Polynomial IntermediateField
open scoped Classical IntermediateField
variable {I M : Type} [Field M] (U : Ultrafilter I)
variable {k : Type} [Field k] [Algebra k M]

namespace Ultra
variable (A : I → IntermediateField k M)

theorem index_coeffs {Q : Polynomial (I → M)}
    (h : ∀ n, (Q.map (germHom U)).coeff n ∈ product U A) :
    ∀ᶠ i in (U : Filter I), ∀ n, (Q.map (atIndex i)).coeff n ∈ A i := by
  have he : ∀ᶠ i in (U : Filter I), ∀ n ∈ Q.support, Q.coeff n i ∈ A i := by
    apply (eventually_all_finite Q.support.finite_toSet).mpr
    intro n _
    have hh := h n
    rw [coeff_map] at hh
    exact (mem_product U).mp hh
  refine he.mono (fun i hi n => ?_)
  rw [coeff_map]
  by_cases hn : n ∈ Q.support
  · exact hi n hn
  rw [notMem_support_iff.mp hn,map_zero]
  exact zero_mem _

theorem algebraic_of_coeffs {D : IntermediateField k M} {P : Polynomial M} {x : M}
    (hn : P ≠ 0) (hc : ∀ n, P.coeff n ∈ D) (he : P.eval x = 0) :
    IsAlgebraic D x := by
  have hl : P ∈ lifts (algebraMap D M) := (lifts_iff_coeff_lifts _).mpr
    fun n => ⟨⟨_,hc n⟩,rfl⟩
  obtain ⟨R,rfl⟩ := (lifts_iff_set_range _).mp hl
  refine ⟨R,fun h => hn (by rw [h,Polynomial.map_zero]),?_⟩
  rwa [← eval_map_algebraMap]

theorem algebraic_at {x : I → M} (h : IsAlgebraic (product U A) (germHom U x)) :
    ∀ᶠ i in (U : Filter I), IsAlgebraic (A i) (x i) := by
  obtain ⟨P,hP,hx⟩ := h
  let j := algebraMap (product U A) (Ultra U M)
  obtain ⟨Q,hQ⟩ := polynomial_lift U (P.map j)
  have hc : ∀ n, (Q.map (germHom U)).coeff n ∈ product U A := by
    intro n
    rw [hQ,coeff_map]
    exact (P.coeff n).property
  have he : (Q.map (germHom U)).eval (germHom U x) = 0 := by
    rw [hQ]
    exact (eval_map_algebraMap P _).trans hx
  have hn : (Q.map (germHom U)).coeff P.natDegree ≠ 0 := by
    rw [hQ,coeff_map]
    exact (_root_.map_ne_zero j).mpr (leadingCoeff_ne_zero.mpr hP)
  filter_upwards [index_coeffs U A hc,eval_zero U Q x |>.mp he,coeff_ne U Q _ hn] with i hi hv hh
  exact algebraic_of_coeffs (fun h => hh (by rw [h,coeff_zero])) hi hv

end Ultra

end Septic.Torus
