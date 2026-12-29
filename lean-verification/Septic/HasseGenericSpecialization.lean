import Septic.HasseCoefficientLift
import Septic.HasseAssignResidues

/-! Записка 55. §7. Редукция пары общих многочленов любых полных степеней m ≥ 1 и n ≥ 6 к b − a, c − a⁶. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {K : Type} [Field K] [CharZero K] {r : K} {P Q : Tri K}
    (hr : r^2 = 21) (hp : 1 ≤ P.totalDegree) (hq : 6 ≤ Q.totalDegree)
    (hi : AlgebraicIndependent ℚ (pairCoefficients P Q P.totalDegree Q.totalDegree))

include hr hp hq hi

theorem generic_specialization :
    ∃ (W : ValuationSubring K) (U Z : Tri W), CharP (Resid W) 17 ∧
      Reduces W r 2 ∧ Reduces W ((3+2*r)/9) 14 ∧
      MvPolynomial.map W.subtype U = P ∧ MvPolynomial.map W.subtype Z = Q ∧
      MvPolynomial.map (IsLocalRing.residue W) U = X 1 - X 0 ∧
      MvPolynomial.map (IsLocalRing.residue W) Z = X 2 - X 0^6 := by
  let A : Tri ℤ := X 1 - X 0
  let B : Tri ℤ := X 2 - X 0^6
  have ha : A.totalDegree ≤ P.totalDegree :=
    (totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_X,max_self];exact hp)
  have hb : B.totalDegree ≤ Q.totalDegree :=
    (totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_X_pow];exact hq)
  letI := finite_terms P.totalDegree
  letI := finite_terms Q.totalDegree
  obtain ⟨W,h17,h2,hl,he⟩ := assign_residues hr hi (pairCoefficients A B P.totalDegree Q.totalDegree)
  obtain ⟨U,Z,hu,hz,hu',hz'⟩ := lift_polynomials le_rfl le_rfl ha hb he
  refine ⟨W,U,Z,h17,h2,hl,hu,hz,?_,?_⟩
  · rw [hu'];simp [A]
  rw [hz'];simp [B]

end Septic.HasseWitt
