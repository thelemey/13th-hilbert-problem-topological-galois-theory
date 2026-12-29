import Septic.FrobeniusDifferential

/-! Записка 54. §5. Коэффициент при степени 16 в разложении по разделяющему параметру. Точная форма не имеет такого слагаемого. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R) (hx : x ∉ pBase k R)

omit [IsAlgClosed k] [CharP R 17] in
theorem last_coeff {F : Type} [Field F] [Algebra F R] {b : F}
    (hm : (minpoly F x).natDegree = 17) {Q : F[X]} (hq : Q.natDegree < 17)
    (he : aeval x (derivative Q) = algebraMap F R b * x^16) : b = 0 := by
  have hh : derivative Q = C b * X^16 := by
    apply sub_eq_zero.mp
    by_contra hn
    have hu : aeval x (derivative Q-C b*X^16) = 0 := by
      rw [aeval_sub,aeval_mul,aeval_C,map_pow,aeval_X,he,sub_self]
    have hl := (natDegree_le_of_dvd (minpoly.dvd F x hu) hn).trans
      (natDegree_sub_le _ _)
    have h₁ := natDegree_derivative_le Q
    have h₂ : (C b * X^16).natDegree ≤ 16 := natDegree_mul_le.trans
      (by rw [natDegree_C,natDegree_X_pow,zero_add])
    omega
  have ht := coeff_eq_zero_of_natDegree_lt
    (show (derivative Q).natDegree < 16 from (natDegree_derivative_le Q).trans_lt (by omega))
  simpa only [hh,coeff_C_mul,coeff_X_pow_self,mul_one] using ht

include hx h
theorem distinguished :
    ∃ d : Derivation k R R, d x = 1 ∧ ∀ a b : R, d a = b^17*x^16 → b = 0 := by
  let E := pBase k R
  have hi := integral_p (power_mem k x)
  have hu := eval_onto hi (generate h hx)
  have hh : ∀ P : E[X], aeval x P = 0 → aeval x (derivative' P) = 0 :=
    stable_kernel (power_mem k x) hx
  let δ : Derivation E R R := Derivation.liftOfSurjective hu (d:=derivative') hh
  have he (P : E[X]) : δ (aeval x P) = aeval x (derivative P) :=
    Derivation.liftOfSurjective_apply hu (d:=derivative') hh P
  have hd : δ x = 1 := by simpa using he X
  refine ⟨δ.restrictScalars k,hd,?_⟩
  intro a b hb
  obtain ⟨P,hP⟩ := hu a
  let Q := P %ₘ minpoly E x
  have hm := minpoly.monic hi
  have ht : (minpoly E x).natDegree = 17 := by
    rw [minpoly_p (power_mem k x) hx,natDegree_X_pow_sub_C]
  have hn : minpoly E x ≠ 1 := fun e => by rw [e,natDegree_one] at ht;contradiction
  have hq : Q.natDegree < 17 := (natDegree_modByMonic_lt P hm hn).trans_eq ht
  have ha : aeval x Q = a := (aeval_modByMonic_eq_self_of_root hm (minpoly.aeval E x)).trans hP
  have hm' : aeval x (derivative Q) = b^17*x^16 := by rw [← he,ha];exact hb
  have hz : (⟨b^17,power_mem k b⟩ : E) = 0 := last_coeff ht hq hm'
  exact Classical.byContradiction fun hb' => pow_ne_zero 17 hb' (congrArg Subtype.val hz)

end Septic.Frobenius
