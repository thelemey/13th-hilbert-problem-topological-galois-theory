import Septic.QuarticMotionTaylor
import Septic.QuarticMotionNilpotentInverse
import Septic.QuarticMotionCotangent

/-! Записка 62. §6. Критерий формальной обратимости через касательные векторы в точке. -/
namespace Septic.QuarticMotion
open Matrix Finset
open scoped Classical
variable {A I : Type} [CommRing A] 
    {J : Ideal A} {a x y z : I → A} {L : Matrix I I A} {F : (I → A) → I → A}
variable {k : Type} [Field k] [Algebra k A] {p q : MvPolynomial I k}
open MvPolynomial
variable [Fintype I] {P : I → MvPolynomial I k}
variable {t : I → k} [DecidableEq I]

noncomputable def velocityAt (t d : I → k) : MvPolynomial I k →ₗ[k] k where
  toFun := gradientAt t d
  map_add' := gradient_add t d
  map_smul' c p := by
    rw [MvPolynomial.smul_eq_C_mul,gradient_mul]
    simp [gradientAt]

omit [DecidableEq I] in
theorem velocity_rule (t d : I → k) : AtPoint (aeval t) (velocityAt t d) :=
  gradient_mul t d

theorem jacobian_unit
    (ht : ∀ D : MvPolynomial I k →ₗ[k] k, AtPoint (aeval t) D →
      (∀ i, D (P i) = 0) → ∀ i, D (X i) = 0) : IsUnit (jacobianAt P t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  have hh : jacobianAt P t *ᵥ (u-v) = 0 := by rw [mulVec_sub,he,sub_self]
  have hu := ht _ (velocity_rule t (u-v)) (fun i => congrFun hh i)
  apply sub_eq_zero.mp
  funext i
  exact (gradient_var (k:=k) t (u-v) i).symm.trans (hu i)

omit [Fintype I] [DecidableEq I] in
theorem aeval_constants (t : I → k) (p : MvPolynomial I k) :
    aeval (algebraMap k A ∘ t) p = algebraMap k A (aeval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,aeval_X];rfl

theorem polynomial_inverse
    (ht : ∀ D : MvPolynomial I k →ₗ[k] k, AtPoint (aeval t) D →
      (∀ i, D (P i) = 0) → ∀ i, D (X i) = 0)
    (hj : IsNilpotent J) (hy : inside J (polySystem P (algebraMap k A ∘ t)-y)) :
    ∃! x, inside J (x-algebraMap k A ∘ t) ∧ polySystem P x = y := by
  apply (poly_first J _ P).inverse _ hj hy
  have he : jacobianAt P (algebraMap k A ∘ t) = (algebraMap k A).mapMatrix (jacobianAt P t) := by
    ext i j
    exact aeval_constants t _
  rw [he]
  exact (jacobian_unit ht).map _

end Septic.QuarticMotion
