import Septic.ProductInside

/-! Записка 61. §6. Продолжение вложения регулярного расширения с фиксацией всех алгебраических констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {C N Ω : Type} [Field C] [Field N] [Field Ω] [Algebra C N] [Algebra C Ω]
    [Algebra N Ω] [IsScalarTower C N Ω]

theorem extend_constant_embedding [CharZero C] (hc : algebraicClosure C N = ⊥)
    (f : N →ₐ[C] Ω) :
    ∃ (T : IntermediateField N Ω) (g : T →+* Ω),
      (∀ a : N, g (algebraMap N T a) = f a) ∧
      ∀ b : Ω, IsAlgebraic C b → ∃ t : T, t.val = b ∧ g t = b := by
  let D := algebraicClosure C Ω
  obtain ⟨T,e,_,he⟩ := tensor_inside hc D.val
  let v : N ⊗[C] D →ₐ[C] Ω :=
    Algebra.TensorProduct.lift f D.val (fun a b => Commute.all _ _)
  let g : T →+* Ω := v.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have hg (a : N) (b : D) : g (e (a ⊗ₜ[C] b)) = f a * b.val := by
    change v (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨T,g,fun a => ?_,fun b hb => ?_⟩
  · have hh : e (a ⊗ₜ[C] (1 : D)) = algebraMap N T a := by
      apply Subtype.ext
      exact (he a 1).trans (mul_one _)
    rw [← hh,hg,OneMemClass.coe_one,mul_one]
  let d : D := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  exact ⟨e ((1 : N) ⊗ₜ[C] d),(he 1 d).trans (by rw [map_one,one_mul];rfl),
    (hg 1 d).trans (by rw [map_one,one_mul])⟩

end Septic.Motions
