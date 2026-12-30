import Septic.MotionsIncidence

/-! Записка 61. §6. Доказательство независимости удалением одного параметра из соотношения. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}

noncomputable def dropCoordinate (j : J) : MvPolynomial J F →ₐ[F] MvPolynomial J F :=
  aeval (fun l => if l = j then 0 else X l)

theorem drop_divides (j : J) (Q : MvPolynomial J F) : X j ∣ Q - dropCoordinate j Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dropCoordinate]
  | add P Q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P l hp =>
    rw [map_mul,show dropCoordinate (F:=F) j (X l) = if l = j then 0 else X l from aeval_X _ _]
    split
    · subst l;rw [mul_zero,sub_zero];exact dvd_mul_left _ _
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left hp _

theorem independent_by_drop (y : J → M) (j : J) (hj : y j ≠ 0)
    (h : ∀ P : MvPolynomial J F, aeval y P = 0 → dropCoordinate j P = 0) :
    AlgebraicIndependent F y := by
  have he (m : ℕ) (Q : MvPolynomial J F) (hm : Q.degreeOf j = m) (hq : aeval y Q = 0) :
      Q = 0 := by
    induction m using Nat.strong_induction_on generalizing Q with
    | h m ih =>
      have hd := drop_divides j Q
      rw [h Q hq,sub_zero] at hd
      obtain ⟨P,rfl⟩ := hd
      by_cases hp : P = 0
      · rw [hp,mul_zero]
      rw [mul_comm,(degreeOf_mul_X_eq_degreeOf_add_one_iff _ _).mpr hp] at hm
      rw [map_mul,aeval_X] at hq
      exact (hp (ih (P.degreeOf j) (by omega) P rfl ((mul_eq_zero.mp hq).resolve_left hj))).elim
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hab
  exact sub_eq_zero.mp (he _ _ rfl (by rw [map_sub,hab,sub_self]))

end Septic.Motions
