import Septic.RegularFractions
import Septic.IntegralProduct
import Septic.NinetyTensorField

/-! Записка 52. Полевое тензорное произведение для композиции с независимым полем функции. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra k K] [IsScalarTower k P K]
    [Algebra k T] [Algebra P T] [IsScalarTower k P T]

noncomputable def tensorChange (K : Type) [Field K] [Algebra P K] [Algebra k K]
    [IsScalarTower k P K] (i : M →ₐ[k] T) : K ⊗[k] M →ₐ[K] K ⊗[P] T :=
  Algebra.TensorProduct.lift (Algebra.ofId K _)
    (((Algebra.TensorProduct.includeRight : T →ₐ[P] K ⊗[P] T).restrictScalars k).comp i)
    (fun _ _ => Commute.all _ _)

theorem tensorChange_elem (i : M →ₐ[k] T) (x : K) (y : M) :
    tensorChange (P:=P) K i (x ⊗ₜ[k] y) = x ⊗ₜ[P] i y := by
  change (x ⊗ₜ[P] (1:T)) * ((1:K) ⊗ₜ[P] i y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem tensor_fractions (i : M →ₐ[k] T) (h : adjoin P (Set.range i) = ⊤)
    (x : K ⊗[P] T) : RegularFraction (tensorChange (P:=P) K i).toRingHom x := by
  let f := (tensorChange (P:=P) K i).toRingHom
  have he (a : K) (b : M) : f (a ⊗ₜ[k] b) = a ⊗ₜ[P] i b := tensorChange_elem i a b
  have hl (a : K) : RegularFraction f (a ⊗ₜ[P] (1:T)) := by
    simpa only [he,map_one] using RegularFraction.image f (a ⊗ₜ[k] (1:M))
  let r : T →ₐ[P] K ⊗[P] T := Algebra.TensorProduct.includeRight
  have hr (b : T) : RegularFraction f (r b) := by
    have hh : b ∈ adjoin P (Set.range i) := by rw [h]; trivial
    induction hh using adjoin_induction with
    | mem b hb =>
      obtain ⟨y,rfl⟩ := hb
      rw [show r (i y) = f ((1:K) ⊗ₜ[k] y) from (he 1 y).symm]
      exact RegularFraction.image f _
    | algebraMap a =>
      rw [r.commutes]
      exact hl (algebraMap P K a)
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | inv b _ hb =>
      by_cases hn : b = 0
      · rw [hn,inv_zero,map_zero]
        simpa only [map_zero] using RegularFraction.image f 0
      exact hb.invert (by rw [← map_mul,mul_inv_cancel₀ hn,map_one])
  induction x with
  | zero => simpa only [map_zero] using RegularFraction.image f 0
  | add _ _ hx hy => exact hx.add hy
  | tmul a b =>
    have hh := (hl a).mul (hr b)
    change RegularFraction f ((a ⊗ₜ[P] (1:T))*((1:K) ⊗ₜ[P] b)) at hh
    rwa [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hh

end Septic.Ninety
