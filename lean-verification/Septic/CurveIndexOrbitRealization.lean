import Septic.CurveIndexOrbitAffine
import Septic.CurveIndexOrbitKernel
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Записка 04. §4. Подстановка в полиномиальное кольцо по общему масштабу. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {j : ℕ} {a b c : R} {s : M}
variable {x : Fin 7 → M} {u v : M}

noncomputable def scaleTuple (x : Fin 7 → M) := fun i => scaleCoeff (x i) 1

theorem scale_inj (hi : Function.Injective x) : Function.Injective (scaleTuple x) := by
  intro i l he
  apply hi
  exact C_injective (mul_right_cancel₀ (pow_ne_zero 1 (X_ne_zero (R:=M))) he)

theorem scale_equation (hj : j = 1 ∨ j = 2) (hi : Function.Injective x)
    (ht : ∀ i, TrinomialRoot j u v (x i)) :
    orderedPoly (scaleTuple x) = sparse j (scaleCoeff u (7-j)) (scaleCoeff v 7) := by
  apply ordered_factor (by omega) (scale_inj hi)
  intro i
  have he := congrArg (C : M →+* M[X]) (show x i^7+u*x i^j+v = 0 from ht i)
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_zero] at he
  unfold scaleTuple scaleCoeff
  rw [pow_one,mul_pow,mul_pow,mul_mul_mul_comm (C u),← pow_add,
    Nat.sub_add_cancel (by omega : j ≤ 7),← add_mul,← add_mul,he,zero_mul]

theorem scale_action (g : M →ₐ[k] M) (a : M) (n : ℕ) :
    Polynomial.mapAlgHom g (scaleCoeff a n) = scaleCoeff (g a) n := by
  simp [scaleCoeff,Polynomial.coe_mapAlgHom]

theorem scale_kernel (hj : j = 1 ∨ j = 2) (hi : Function.Injective x)
    (ht : ∀ i, TrinomialRoot j u v (x i))
    (ha : AlgebraicIndependent k (twoCoeffs (scaleCoeff u (7-j)) (scaleCoeff v 7)))
    (hg : ∀ i l, ∃ g : M →ₐ[k] M, g u = u ∧ g v = v ∧
      ∀ a, g (x a) = x (Equiv.swap i l a)) :
    sparseIdeal k j = RingHom.ker (MvPolynomial.aeval (scaleTuple x) : RootVars k →ₐ[k] M[X]) := by
  apply ordered_kernel hj (scale_inj hi) (scale_equation hj hi ht) ha
  intro i l
  obtain ⟨g,hu,hv,he⟩ := hg i l
  exact ⟨Polynomial.mapAlgHom g,by rw [scale_action,hu],by rw [scale_action,hv],fun a =>
    by rw [scaleTuple,scale_action,he]; rfl⟩

end Septic.CurveIndex
