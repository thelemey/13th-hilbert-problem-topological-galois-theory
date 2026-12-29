import Septic.FrobeniusImage
import Mathlib.Algebra.Polynomial.Derivation

/-! Записка 54. §5. Каждый элемент вне образа Фробениуса порождает поле над этим образом. Существует дифференцирование с заданной производной образующего. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}

noncomputable abbrev pBase (k R : Type) [Field k] [IsAlgClosed k] [Field R] [CharP R 17]
    [Algebra k R] := powers (⊤ : IntermediateField k R)

theorem power_mem (k : Type) [Field k] [IsAlgClosed k] [Algebra k R] (x : R) :
    x^17 ∈ pBase k R := ⟨x,trivial,rfl⟩

theorem outside (hn : x ∉ pBase k R) : Transcendental k x := by
  intro ha
  have hh := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k R)] at hh
  exact hn ((show (⊥ : IntermediateField k R) ≤ pBase k R from bot_le) hh)

theorem generate (h : CurveField k R) (hn : x ∉ pBase k R) :
    (pBase k R)⟮x⟯ = ⊤ := by
  have hd : finrank (pBase k R) R = 17 := rank_seventeen h (outside hn)
  have he := finrank_mul_finrank (pBase k R) (pBase k R)⟮x⟯ R
  rw [simple_p (power_mem k x) hn,hd] at he
  exact finrank_eq_one_iff_eq_top.mp (by omega)

omit [IsAlgClosed k] [CharP R 17] in
theorem eval_onto (hi : IsIntegral A x) (hg : A⟮x⟯ = ⊤) :
    Function.Surjective (aeval x : A[X] →ₐ[A] R) := by
  intro y
  have hy : y ∈ A⟮x⟯.toSubalgebra := show y ∈ A⟮x⟯ by rw [hg];trivial
  rw [adjoin_simple_toSubalgebra_of_integral hi,Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact hy

set_option synthInstance.maxHeartbeats 130000 in
omit [IsAlgClosed k] in
theorem stable_kernel (hp : x^17 ∈ A) (hn : x ∉ A) (P : A[X]) (hz : aeval x P = 0) :
    aeval x (derivative P) = 0 := by
  obtain ⟨q,rfl⟩ := minpoly.dvd A x hz
  rw [derivative_mul,aeval_add,aeval_mul,aeval_mul,minpoly.aeval,zero_mul,add_zero]
  rw [minpoly_p hp hn,derivative_sub,derivative_C,derivative_X_pow,
    (CharP.cast_eq_zero_iff A 17 17).mpr (dvd_refl _)]
  simp

theorem normalized_derivation (h : CurveField k R) (hn : x ∉ pBase k R) :
    ∃ d : Derivation k R R, d x = 1 := by
  let A := pBase k R
  have hu := eval_onto (integral_p (power_mem k x)) (generate h hn)
  have hh : ∀ P : A[X], aeval x P = 0 → aeval x (derivative' P) = 0 :=
    stable_kernel (power_mem k x) hn
  let d : Derivation A R R := Derivation.liftOfSurjective hu (d:=derivative') hh
  refine ⟨d.restrictScalars k,?_⟩
  have hd : d (aeval x (X : A[X])) = aeval x (derivative (X : A[X])) :=
    Derivation.liftOfSurjective_apply hu (d:=derivative') hh X
  rw [aeval_X,derivative_X,map_one] at hd
  exact hd

end Septic.Frobenius
