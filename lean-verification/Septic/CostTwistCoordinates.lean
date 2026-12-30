import Septic.CostPlanePersistence

/-! Записка 60. §4. Тривиализация скрученного линейного пространства в степенном базисе алгебры уравнения. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}

noncomputable def rootChange (x : Fin n → M) : (Fin n → M) →ₗ[M] (Fin n → M) :=
  (Matrix.vandermonde x).mulVecLin

theorem root_change_apply (x v : Fin n → M) (i) :
    rootChange x v i = ∑ j, x i ^ j.val * v j := by
  change (Matrix.vandermonde x).mulVec v i = _
  simp only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply]

theorem root_change_bijective (hi : Function.Injective x) :
    Function.Bijective (rootChange x) := by
  suffices hh : Function.Injective (rootChange x) from
    ⟨hh,LinearMap.injective_iff_surjective.mp hh⟩
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hi)))

noncomputable def twisted (x : Fin n → M) (B : Fin n × Fin (m+1) → M)
    (u : Fin n × Fin (m+1)) : M := ∑ j, x u.1 ^ j.val * B (j,u.2)

theorem root_change_plane (x : Fin n → M) (B : Fin n × Fin (m+1) → M)
    (t : Fin (m+1) → M) : rootChange x (plane B t) = plane (twisted x B) t := by
  funext i
  simp only [root_change_apply,plane,twisted,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem twist_action {g : Equiv.Perm (Fin n)} {σ : M →+* M}
    (hx : ∀ i, σ (x i) = x (g i)) (hb : ∀ u, σ (B u) = B u) (i l) :
    σ (twisted x B (i,l)) = twisted x B (g i,l) := by
  simp only [twisted,map_sum,map_mul,map_pow,hx,hb]

theorem twist_plane_action {g : Equiv.Perm (Fin n)} {σ : M →+* M}
    (hx : ∀ i, σ (x i) = x (g i)) (hb : ∀ u, σ (B u) = B u) (t : Fin (m+1) → M) (i) :
    σ (plane (twisted x B) t i) = plane (twisted x B) (σ ∘ t) (g i) := by
  simp only [plane,map_sum,map_mul,twist_action hx hb,Function.comp_apply]

end Septic.Cost
