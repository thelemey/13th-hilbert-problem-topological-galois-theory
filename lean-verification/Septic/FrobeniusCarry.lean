import Septic.FrobeniusDifferential

/-! Записка 54. §5. Аддитивность класса y¹⁶dy по модулю точных форм. Вычисление с целочисленным многочленом. -/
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

def carry (x y : R) :=
  (x^1*y^16+y^1*x^16) +
  8*(x^2*y^15+y^2*x^15) +
  40*(x^3*y^14+y^3*x^14) +
  140*(x^4*y^13+y^4*x^13) +
  364*(x^5*y^12+y^5*x^12) +
  728*(x^6*y^11+y^6*x^11) +
  1144*(x^7*y^10+y^7*x^10) +
  1430*(x^8*y^9+y^8*x^9)

set_option maxHeartbeats 2600000 in
omit [CharP R 17] [IsAlgClosed k] in
theorem carry_derivative (d : Derivation k R R) (x y : R) :
    d (carry x y) = (x+y)^16*d (x+y) - (x^16*d x + y^16*d y) := by
  unfold carry
  simp only [map_add,d.leibniz,d.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  rw [derivative_numeral d 8,
    derivative_numeral d 40,
    derivative_numeral d 140,
    derivative_numeral d 364,
    derivative_numeral d 728,
    derivative_numeral d 1144,
    derivative_numeral d 1430]
  norm_num
  ring

noncomputable def logTerm (k : Type) [Field k] [Algebra k R] (x : R) : Ω[R⁄k] :=
  x^16 • D k R x

omit [CharP R 17] [IsAlgClosed k] in
theorem log_add (k : Type) [Field k] [Algebra k R] (x y : R) :
    Exact (logTerm k (x+y) - (logTerm k x + logTerm k y)) := by
  refine ⟨carry x y,test_equal fun d => ?_⟩
  simp only [logTerm,map_sub,map_add,map_smul,smul_eq_mul,
    Derivation.liftKaehlerDifferential_comp_D,carry_derivative]

omit [CharP R 17] [IsAlgClosed k] in
theorem log_mul (k : Type) [Field k] [Algebra k R] (x y : R) :
    logTerm k (x*y) = x^17 • logTerm k y + y^17 • logTerm k x := by
  apply test_equal
  intro d
  simp only [logTerm,map_add,map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D,d.leibniz]
  ring

end Septic.Frobenius
