import Septic.WildPole
import Septic.WildCurve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 56. §3. Полюс порядка один или два влечёт неприводимость над полем кривой. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [IsScalarTower k K L] [IsAlgClosed k] [CharP K 17] (h : CurveField k K)

omit [IsAlgClosed k] [CharP K 17] [Algebra k L] [IsScalarTower k K L] in
theorem generate (K : Type) [Field K] [Algebra K L] (z : L) :
    K⟮(⟨z,mem_adjoin_simple_self K z⟩ : K⟮z⟯)⟯ = ⊤ := by
  apply IntermediateField.map_injective K⟮z⟯.val
  rw [adjoin_map,Set.image_singleton]
  ext a
  exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩

variable (hv : CurvePlace k v) (hb : placeOrder v b = -1 ∨ placeOrder v b = -2)
include h hv hb

theorem step_degree_exact (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤) :
    finrank K L = 17 := by
  letI := charP_of_injective_algebraMap' K L 17
  obtain ⟨hf,ha⟩ := step_galois hz hg
  obtain ⟨w,hw,he⟩ := extend_place (upstairs (L:=L) h) hv
  exact (step_ramified hz hg hv hw he hb).2.2

theorem step_irreducible : Irreducible (stepPoly b) := by
  have hn : (stepPoly b).degree ≠ 0 := by
    intro he
    have hd := step_degree b
    rw [natDegree_eq_of_degree_eq_some he] at hd
    contradiction
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (stepPoly b) hn
  let A := K⟮x⟯
  let y : A := ⟨x,mem_adjoin_simple_self K x⟩
  have hy : y^17-y = algebraMap K A b := by
    apply A.val.injective
    rw [map_sub,map_pow]
    exact (step_eval x b).mp hx
  have hr := step_degree_exact h hv hb hy (generate K x)
  rw [← step_minpoly hy (generate K x) hr]
  exact minpoly.irreducible (step_integral hy)

end Septic.Wild
