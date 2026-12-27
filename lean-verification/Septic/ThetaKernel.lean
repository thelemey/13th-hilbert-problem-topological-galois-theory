import Septic.ThetaDirection
import Septic.PlaneKernel
import Septic.ConstantTower

/-! Записка 41, §10. Первое ядро берётся в поле образующего A,
а область определения J — дифференцирования самого поля E. -/
namespace Septic
open Module Submodule

variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra k A] [Algebra k M] [Algebra E A] [Algebra E M] [Algebra A M]
    [IsScalarTower k E A] [IsScalarTower k E M] [IsScalarTower k A M] [IsScalarTower E A M]
    [CharZero E] [CharZero A] [FiniteDimensional E A] [FiniteDimensional E M]

theorem derivative_map (δ : Derivation k E E) (x : A) :
    derivativeEval k E (algebraMap A M x) δ =
      algebraMap A M (derivativeEval k E x δ) := by
  letI := FiniteDimensional.right E A M
  have he := (unique_extension (M := M) δ).unique (prolong_spec δ)
    ((prolong_spec (P := A) δ).trans (prolong_spec (P := M) (prolong A δ)))
  change prolong M δ (algebraMap A M x) = _
  rw [he,prolong_spec _ _]
  rfl

noncomputable abbrev quadPlane (E : Type) [Field E] [Algebra E A] (x : A) :=
  span E ({1,x,x^2} : Set A)

theorem derivative_in_plane (δ : Derivation k E E) (x : A) :
    derivativeEval k E x δ ∈ quadPlane E x ↔
      ∃ a b c : E, derivativeEval k E (algebraMap A M x) δ =
        algebraMap E M a + algebraMap E M b * algebraMap A M x +
          algebraMap E M c * (algebraMap A M x)^2 := by
  rw [quadPlane,mem_three_span,derivative_map]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply exists_congr
  intro c
  rw [← (algebraMap A M).injective.eq_iff,map_add,map_add,map_mul,map_mul,map_mul,
    map_pow,map_one,mul_one,← IsScalarTower.algebraMap_apply E A M,
    ← IsScalarTower.algebraMap_apply E A M,← IsScalarTower.algebraMap_apply E A M]

variable [CharZero M] [IsGalois E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {y : Label → M} (hy : PermutesSeven ρ y)
    (hi : Function.Injective y) (ht : Algebra.trdeg k E = 3)

include hy hi ht in
theorem theta_kernel (i : Label) {x : A} (hx : algebraMap A M x = y i) :
    theta k y = 0 ↔ LinearMap.ker ((quadPlane E x).mkQ.comp (derivativeEval k E x)) ≠ ⊥ := by
  rw [theta_derivative_iff ρ hy hi ht i,quotient_ker_iff]
  apply exists_congr
  intro δ
  rw [derivative_in_plane (M := M),hx]

end Septic
