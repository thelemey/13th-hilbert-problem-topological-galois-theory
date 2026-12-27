import Septic.ParameterPlace
import Septic.FreeParameter

/-! Записка 44, §9. Независимость после специализации влечёт
независимость до специализации при вложении коэффициентов. -/
namespace Septic
open IntermediateField MvPolynomial
variable {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω]
    {A : IntermediateField F Ω} {V : ValuationSubring Ω}
    {j : A →+* Resid V} {x y : ι → Ω}

theorem reduces_aeval {z : ι → A} (hj : ∀ a : A, Reduces V (a : Ω) (j a))
    (hr : ∀ i, Reduces V (y i) (j (z i))) (p : MvPolynomial ι F) :
    Reduces V (aeval y p) (j (aeval z p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact hj (algebraMap F A a)
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X]
    exact hp.mul (hr i)

theorem independent_of_specialization (hj : ∀ a : A, Reduces V (a : Ω) (j a))
    (hx : ∀ i, x i ∈ A) (hr : ∀ i, Reduces V (y i) (j ⟨x i,hx i⟩))
    (hi : AlgebraicIndependent F x) : AlgebraicIndependent F y := by
  let z : ι → A := fun i => ⟨x i,hx i⟩
  have ha : AlgebraicIndependent F z := AlgebraicIndependent.of_comp A.val hi
  rw [algebraicIndependent_iff_injective_aeval] at ha ⊢
  intro p q hp
  have he := reduces_aeval (z := z) hj hr p
  rw [hp] at he
  exact ha (j.injective (he.unique (reduces_aeval (z := z) hj hr q)))

end Septic
