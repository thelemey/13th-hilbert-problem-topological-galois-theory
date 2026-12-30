import Septic.IntegralProduct
import Mathlib.RingTheory.FiniteStability

/-! Записка 04. §7, лемма 4. Целостность расширения аффинного координатного кольца и универсальная точка. -/
namespace Septic.CurveIndex
open MvPolynomial
open scoped Classical TensorProduct
variable {k M D I : Type} [Field k] [Field M] [Field D] [Algebra k M] [Algebra D M]
    {P : Ideal (MvPolynomial I k)}

theorem left_tensor_domain (k M A : Type) [Field k] [IsAlgClosed k] [Field M]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra k M] : IsDomain (M ⊗[k] A) := by
  let e := Algebra.TensorProduct.comm k M A
  letI : NoZeroDivisors (A ⊗[k] M) :=
    ⟨fun h => or_iff_not_imp_left.mpr fun ha => by_contra fun hb =>
      integral_product_ne ha hb h⟩
  letI := e.injective.noZeroDivisors _ (map_zero e) (map_mul e)
  exact NoZeroDivisors.to_isDomain _

noncomputable def universalTuple (M : Type) [Field M] [Algebra k M] (P : Ideal (MvPolynomial I k)) :
    I → M ⊗[k] (MvPolynomial I k ⧸ P) :=
  fun i => (1:M) ⊗ₜ[k] (Ideal.Quotient.mk P (X i))

theorem universal_kills (M : Type) [Field M] [Algebra k M] {p : MvPolynomial I k}
    (hp : p ∈ P) : aeval (universalTuple M P) p = 0 := by
  let A := MvPolynomial I k ⧸ P
  let f : MvPolynomial I k →ₐ[k] M ⊗[k] A :=
    Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k P)
  have he : aeval (universalTuple M P) = f := by
    ext i
    rw [aeval_X]
    rfl
  rw [he]
  change (1:M) ⊗ₜ[k] Ideal.Quotient.mk P p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,TensorProduct.tmul_zero]

theorem universal_eval {x : I → M} (h : x ∈ zeroLocus M P) :
    ∃ f : M ⊗[k] (MvPolynomial I k ⧸ P) →ₐ[M] M, ∀ i, f (universalTuple M P i) = x i := by
  let r := Ideal.Quotient.liftₐ P (aeval x) (mem_zeroLocus_iff.mp h)
  let f := Algebra.TensorProduct.lift (AlgHom.id M M) r (fun _ _ => Commute.all _ _)
  refine ⟨f,fun i => ?_⟩
  change (1:M) * aeval x (X i : MvPolynomial I k) = x i
  rw [one_mul,aeval_X]

end Septic.CurveIndex
