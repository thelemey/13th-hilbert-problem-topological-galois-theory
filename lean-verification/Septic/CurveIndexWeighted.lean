import Septic.PolynomialCriterion
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Algebra.Tower

/-! Записка 04. §7. Инвариантные линейные формы на произведении с собственной кривой. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField
open scoped Classical IntermediateField
variable {F P T G : Type} [Group G] [Fintype G] [MulAction G Label] [Field F] [Field P] [Field T]
    [Algebra F P] [Algebra F T] [Algebra P T] [IsScalarTower F P T]
    {τ : G →* (P ≃ₐ[F] P)} {x : Label → T}

noncomputable def weighted (τ : G →* (P ≃ₐ[F] P)) (x : Label → T) : P →ₗ[F] T where
  toFun a := ∑ g : G, algebraMap P T (τ g a) * x (g • (0:Label))
  map_add' a b := by simp only [map_add,add_mul,sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply,Algebra.smul_def,map_mul,AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply F P T,mul_sum,mul_assoc]

theorem weighted_eq (τ : G →* (P ≃ₐ[F] P)) (x : Label → T) (a : P) :
    weighted τ x a = ∑ g : G, algebraMap P T (τ g a) * x (g • (0:Label)) := rfl

theorem weighted_fixed (g : G) (γ : T ≃ₐ[F] T)
    (hp : ∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a))
    (hx : ∀ i, γ (x i) = x (g • i)) (a : P) : γ (weighted τ x a) = weighted τ x a := by
  rw [weighted_eq,map_sum]
  have he (r : G) : γ (algebraMap P T (τ r a) * x (r • (0:Label))) =
      algebraMap P T (τ (g*r) a) * x ((g*r) • (0:Label)) := by
    rw [map_mul,hp,hx,map_mul,AlgEquiv.mul_apply,mul_smul]
  simp only [he]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun r => algebraMap P T (τ r a) * x (r • (0:Label)))

theorem weighted_map {N : Type} [Field N] [Algebra P N] [Algebra F N] [IsScalarTower F P N]
    (i : T →ₐ[P] N) (a : P) : i (weighted τ x a) = weighted τ (i ∘ x) a := by
  simp only [weighted_eq,map_sum,map_mul,i.commutes,Function.comp_apply]

end Septic.CurveIndex
