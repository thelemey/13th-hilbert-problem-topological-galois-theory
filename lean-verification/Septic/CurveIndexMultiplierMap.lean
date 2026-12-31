import Septic.CurveIndexMultiplierLift
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Записка 04. §2, лемма 3. Множитель на общей прямой эквивариантной рациональной карты. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
open scoped TensorProduct
variable {E : Type} [Field E] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {z : E ⊗[k] V}

noncomputable def tensorAction (σ : G →* (E ≃ₐ[k] E)) (A : G → V ≃ₗ[k] V) (g : G) :=
  TensorProduct.map (σ g).toLinearMap (A g).toLinearMap

theorem tensor_semilinear (σ : G →* (E ≃ₐ[k] E)) (A : G → V ≃ₗ[k] V)
    (g : G) (a : E) (z : E ⊗[k] V) :
    tensorAction σ A g (a • z) = σ g a • tensorAction σ A g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul x y =>
    simp [tensorAction,TensorProduct.smul_tmul',smul_eq_mul]

theorem HasMultiplier.tensor (ha : HasMultiplier A c) (σ : G →* (E ≃ₐ[k] E))
    (g h : G) (z : E ⊗[k] V) :
    tensorAction σ A g (tensorAction σ A h z) =
      algebraMap k E (c g h) • tensorAction σ A (g*h) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | tmul x y =>
    rw [algebraMap_smul]
    simp only [tensorAction,TensorProduct.map_tmul,LinearEquiv.coe_coe,AlgEquiv.toLinearMap_apply,
      map_mul]
    rw [ha g h y,TensorProduct.tmul_smul]
    rfl

theorem HasMultiplier.on_line (ha : HasMultiplier A c) {u : G → E} (hz : z ≠ 0)
    (hu : ∀ g, tensorAction σ A g z = u g • z) (g h : G) :
    u g * σ g (u h) = algebraMap k E (c g h) * u (g*h) := by
  have he := ha.tensor σ g h z
  rw [hu,tensor_semilinear,hu,hu,smul_smul,smul_smul,mul_comm (σ g _)] at he
  exact smul_left_injective E hz he

end Septic.CurveIndex
