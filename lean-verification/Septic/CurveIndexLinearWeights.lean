import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.PrimitiveElement

/-! Записка 04. §7, лемма 4. Интерполяция на свободной орбите для произвольного линейного действия. -/
namespace Septic.CurveIndex
open Finset Matrix Polynomial
open scoped Classical Matrix
variable {k E G I : Type} [Field k] [Field E] [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {R : G →* Matrix I I k} {u : E}

noncomputable def orbitWeightPoly (σ : G →* (E ≃ₐ[k] E)) (u : E) (g : G) : E[X] :=
  ∏ h ∈ univ.erase 1, (X - C (σ (g*h) u))

theorem weight_eval (σ : G →* (E ≃ₐ[k] E)) (u c : E) (g : G) :
    (orbitWeightPoly σ u g).eval c = ∏ h ∈ univ.erase 1, (c - σ (g*h) u) := by
  simp [orbitWeightPoly,Polynomial.eval_prod]

theorem weight_fixed (σ : G →* (E ≃ₐ[k] E)) (u : E) (c : k) (s g : G) :
    σ s ((orbitWeightPoly σ u g).eval (algebraMap k E c)) =
      (orbitWeightPoly σ u (s*g)).eval (algebraMap k E c) := by
  rw [weight_eval,weight_eval,map_prod]
  apply prod_congr rfl
  intro h _
  rw [map_sub,(σ s).commutes,mul_assoc,map_mul σ s,AlgEquiv.mul_apply]

theorem weight_zero (σ : G →* (E ≃ₐ[k] E)) (u : E) {g : G} (hg : g ≠ 1) :
    (orbitWeightPoly σ u g).eval u = 0 := by
  rw [weight_eval]
  apply prod_eq_zero (mem_erase.mpr ⟨inv_ne_one.mpr hg,mem_univ g⁻¹⟩)
  rw [mul_inv_cancel,map_one,AlgEquiv.one_apply,sub_self]

theorem weight_nonzero (hi : Function.Injective (fun g => σ g u)) :
    (orbitWeightPoly σ u 1).eval u ≠ 0 := by
  rw [weight_eval]
  refine prod_ne_zero_iff.mpr fun h hh => sub_ne_zero.mpr ?_
  intro he
  apply (mem_erase.mp hh).1
  apply hi
  simpa only [one_mul,map_one,AlgEquiv.one_apply] using he.symm

end Septic.CurveIndex
