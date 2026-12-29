import Septic.WildReduction

/-! Записка 56. §4. Равенство степеней в смешанной характеристике и порождение всего поля вычетов. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt IsLocalRing
open scoped Classical IntermediateField
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {V : ValuationSubring M} {W : ValuationSubring N}
    {b : M} {y : N} {u : Resid V} {z : Resid W}
variable [Algebra (Resid V) (Resid W)] (hv : ExtendsPlace V W (algebraMap (Resid V) (Resid W)))
    (hy : y^17-y = algebraMap M N b) (hg : M⟮y⟯ = ⊤)
    (hz : z^17-z = algebraMap (Resid V) (Resid W) u)
    (hi : Irreducible (stepPoly u))

include hi hz

omit [Algebra M N] in
theorem residual_degree : (minpoly (Resid V) z).natDegree = 17 := by
  rw [← minpoly.eq_of_irreducible_of_monic hi ((step_eval _ _).mpr hz) (step_monic _),
    step_degree]

omit [Algebra M N] in
theorem residual_independent : LinearIndependent (Resid V) (fun i : Fin 17 => z ^ i.val) := by
  have hh := linearIndependent_pow (K:=Resid V) z
  rw [residual_degree hz hi] at hh
  exact hh

include hv hy hg

theorem saturated_step :
    finrank M N = 17 ∧ minpoly M y = stepPoly b ∧
      (Resid V)⟮z⟯ = ⊤ ∧ finrank (Resid V) (Resid W) = 17 := by
  letI := step_finite hy hg
  letI := adjoin.finiteDimensional (step_integral hz)
  have he : finrank (Resid V) (Resid V)⟮z⟯ = 17 := by
    rw [adjoin.finrank (step_integral hz),residual_degree hz hi]
  have hb : BaseResidue M (Resid V) W := hv.base
  obtain ⟨hr,hs⟩ := hb.saturated ((Resid V)⟮z⟯) (by rw [he];exact step_bound hy hg)
  have hd := hr.trans he
  rw [hs,IntermediateField.finrank_top'] at he
  exact ⟨hd,step_minpoly hy hg hd,hs,he⟩

end Septic.Wild
