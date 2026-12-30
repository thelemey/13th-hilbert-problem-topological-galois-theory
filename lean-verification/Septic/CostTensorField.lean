import Septic.CostTensor

/-! Записка 60. §3. Образ малой алгебры в выбранной компоненте есть поле той же степени трансцендентности. -/
namespace Septic.Cost
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000
open Torus Descent IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E L : IntermediateField k Ω}
    {B : Type} [Field B] [Algebra k B] [Algebra B E] [Algebra B Ω]
    [IsScalarTower k B Ω] [IsScalarTower B E Ω] {d : ℕ} {R : Type} [CommRing R] [Algebra B R]
    [Module.Finite B R] {f : E ⊗[B] R →ₐ[E] Ω}

noncomputable def smallMap (f : E ⊗[B] R →ₐ[E] Ω) : R →ₐ[B] Ω :=
  (f.restrictScalars B).comp Algebra.TensorProduct.includeRight

omit [Algebra k B] [IsScalarTower k B Ω] in
theorem small_algebraic {x : Ω} (hx : x ∈ (smallMap f).range) : IsAlgebraic B x := by
  obtain ⟨b,rfl⟩ := hx
  exact ((Algebra.IsIntegral.isIntegral (R:=B) b).map (smallMap f)).isAlgebraic

noncomputable def imageOverBase (f : E ⊗[B] R →ₐ[E] Ω) : IntermediateField B Ω :=
  (smallMap f).range.toIntermediateField fun x hx =>
    (smallMap f).range.inv_mem_of_algebraic (x:=⟨x,hx⟩) (small_algebraic hx)

noncomputable def imageField (f : E ⊗[B] R →ₐ[E] Ω) : IntermediateField k Ω :=
  (imageOverBase f).restrictScalars k

theorem mem_image {x : Ω} : x ∈ imageField f ↔ ∃ b, f ((1:E) ⊗ₜ[B] b) = x := Iff.rfl

theorem image_dimension (f : E ⊗[B] R →ₐ[E] Ω) :
    Algebra.trdeg k (imageField f) = Algebra.trdeg k B := by
  let D := imageOverBase f
  letI : Algebra.IsAlgebraic B D := ⟨fun z =>
    (isAlgebraic_algHom_iff D.val D.val.injective).mp (small_algebraic (f:=f) z.property)⟩
  letI : FaithfulSMul B D :=
    (faithfulSMul_iff_algebraMap_injective B D).mpr (algebraMap B D).injective
  have he := trdeg_add_eq k B (A:=D)
  rw [trdeg_eq_zero (R:=B),add_zero] at he
  exact he.symm

theorem tensor_spans (z : E ⊗[B] R) : f z ∈ E ⊔ imageField f := by
  induction z with
  | zero => rw [map_zero];exact zero_mem _
  | add z w hz hw => rw [map_add];exact add_mem hz hw
  | tmul a b =>
    have he : f (a ⊗ₜ[B] b) = algebraMap E Ω a * f ((1:E) ⊗ₜ[B] b) := by
      rw [← f.commutes,← map_mul]
      change _ = f ((a ⊗ₜ[B] (1:R)) * ((1:E) ⊗ₜ[B] b))
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he]
    exact mul_mem ((show E ≤ E ⊔ imageField f from le_sup_left) a.property)
      ((show imageField f ≤ E ⊔ imageField f from le_sup_right) (mem_image.mpr ⟨b,rfl⟩))

end Septic.Cost
