import Septic.PriceCutIndependent
import Septic.PriceCutPolynomial

/-! Записка 58. §8. Подстановка свободного члена описывает ядро вычисления целиком. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k U M : Type} [Field k] [Field U] [Field M] [Algebra k U]
    [Algebra k M] [Algebra U M] [IsScalarTower k U M] {n : ℕ}
    {f : Fin n → U} {t : Fin n → M} {q : Fin n}

noncomputable def cutSubstitution (f : Fin n → U) : Fin (n+1) → MvPolynomial (Fin n) U :=
  Fin.cons (∑ i, C (f i) * X i) X

theorem cut_remainder (f : Fin n → U) (p : MvPolynomial (Fin (n+1)) U) :
    cutPolynomial f ∣ p - rename Fin.succ (aeval (cutSubstitution f) p) := by
  let g := (rename (R:=U) (Fin.succ : Fin n → Fin (n+1))).comp (aeval (cutSubstitution f))
  have hx (i) : cutPolynomial f ∣ X i - g (X i) := by
    cases i using Fin.cases
    · simp [g,cutSubstitution,cutPolynomial]
    simp [g,cutSubstitution]
  change cutPolynomial f ∣ p - g p
  induction p using MvPolynomial.induction_on with
  | C a => simp [g]
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,show p * X i - g p * g (X i) =
      (p - g p) * X i + g p * (X i - g (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hx i) _)

theorem cut_equation (f : Fin n → U) (ht : AlgebraicIndependent U t)
    (p : MvPolynomial (Fin (n+1)) U) :
    aeval (cutCoords t f) p = 0 ↔ cutPolynomial f ∣ p := by
  constructor
  · intro hp
    have he : (fun i => aeval t (cutSubstitution f i)) = cutCoords t f := by
      funext i
      cases i using Fin.cases
      · simp [cutSubstitution,cutCoords,incidenceValue,mul_comm]
      simp [cutSubstitution,cutCoords]
    have hz : aeval (cutSubstitution f) p = 0 := by
      apply ht.eq_zero_of_aeval_eq_zero
      rw [comp_aeval_apply,he,hp]
    simpa only [hz,map_zero,sub_zero] using cut_remainder f p
  rintro ⟨p,rfl⟩
  have hz : aeval (cutCoords t f) (cutPolynomial f) = 0 := by
    simp [cutPolynomial,cutCoords,incidenceValue,mul_comm]
  rw [map_mul,hz,zero_mul]

end Septic.Price
