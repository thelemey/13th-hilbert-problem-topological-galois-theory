import Septic.HasseBranchSplit

/-! Записка 55. §4. Отождествление с фактором по постоянному столбцу. Размерность отрицательной прямой. -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {d : R}

namespace Branch

theorem chart_const (c : R) : chart R (fun _ => c) = 0 := by
  funext i
  simp [chart]

theorem chart_onto (hd : 2*d = 1) : Function.Surjective (chart R) := by
  intro v
  obtain ⟨x,hx⟩ := (adapted hd).surjective (Fin.cons 0 v)
  change adapt R x = _ at hx
  refine ⟨x,?_⟩
  funext i
  rw [← adapt_succ,hx,Fin.cons_succ]

theorem chart_ker (hd : 2*d = 1) : LinearMap.ker (chart R) = R ∙ (1 : Label → R) := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x 0,?_⟩
    apply (adapted hd).injective
    change adapt R (x 0 • 1) = adapt R x
    have hh : x 0 • (1 : Label → R) = fun _ => x 0 := by ext;simp
    rw [hh]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [adapt_succ,adapt_succ,chart_const,hx]
  rintro ⟨c,rfl⟩
  rw [map_smul,show chart R 1 = 0 from chart_const _,smul_zero]

noncomputable def eigencoordinates (hd : 2*d = 1) :
    ((Label → R) ⧸ R ∙ (1 : Label → R)) ≃ₗ[R] (Fin 6 → R) :=
  (Submodule.quotEquivOfEq _ _ (chart_ker hd).symm).trans
    ((chart R).quotKerEquivOfSurjective (chart_onto hd))

theorem chart_swap (x : Label → R) (i : Fin 6) :
    chart R (x ∘ Equiv.swap 1 2) i = (if i = 0 then -1 else 1) * chart R x i := by
  fin_cases i
  · change x 2 - x 1 = (-1:R) * (x 1 - x 2)
    ring
  · change (x 2 - x 0) + (x 1 - x 0) = (1:R) * ((x 1 - x 0) + (x 2 - x 0))
    ring
  all_goals exact (one_mul _).symm


end Branch

end Septic.HasseWitt
