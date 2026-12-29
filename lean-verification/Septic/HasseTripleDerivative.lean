import Septic.HasseTripleEval
import Septic.DifferentialCriterion

/-! Записка 55. §6. Цепное правило для двух переменных над полем, содержащим коэффициенты и первую координату. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {R A Ω : Type} [CommRing R] [Field A] [Field Ω] [Algebra A Ω]
    {f : R →+* Ω} {a b c : Ω}

theorem derive_three (D : Derivation A Ω Ω) (hf : ∀ r, D (f r) = 0) (ha : D a = 0)
    (b c : Ω) (P : Tri R) :
    D (atThree f a b c P) = atThree f a b c (pderiv 1 P)*D b +
      atThree f a b c (pderiv 2 P)*D c := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [atThree_C,hf]
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X p i hp =>
    have he : D (![a,b,c] i) =
        (if i = 1 then 1 else 0)*D b + (if i = 2 then 1 else 0)*D c := by
      fin_cases i <;> simp [ha]
    simp only [map_mul,D.leibniz,smul_eq_mul,hp,pderiv_mul,map_add,derivative_variable,
      atThree_X,he]
    ring

theorem algebraic_of_derivations [CharZero Ω] {z : Ω}
    (h : ∀ D : Derivation A Ω Ω, D z = 0) : IsAlgebraic A z := by
  by_contra hn
  have ht : Transcendental A z := hn
  obtain ⟨d,hd⟩ := coordinates_of_independent (algebraicIndependent_iff_transcendental.mpr ht)
  have he : d 0 z = 1 := hd 0 0
  exact zero_ne_one ((h (d 0)).symm.trans he)

end Septic.HasseWitt
