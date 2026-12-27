import Septic.FractionValues

/-! Записка 44, следствие 4. Исключение дробно-линейной замены
вынуждает точную степень два, даже после сокращения общих делителей. -/
namespace Septic
open Polynomial
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {t z : Label → M} {P Q H : F[X]}

theorem FractionValues.cancel (h : FractionValues (H*P) (H*Q) t z) :
    FractionValues P Q t z := by
  have hn (i) := h.1 i
  simp only [map_mul] at hn
  refine ⟨fun i => right_ne_zero_of_mul (hn i),fun i => ?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hn i))
  rw [← mul_assoc,← map_mul,h.2,map_mul]

theorem FractionValues.exact_degree (h : FractionValues P Q t z)
    (hz : Function.Injective z) (hn : ¬ ProjectivePair t z)
    (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2) :
    max P.natDegree Q.natDegree = 2 ∧ IsRelPrime P Q := by
  have hu : ¬ (P.natDegree ≤ 1 ∧ Q.natDegree ≤ 1) :=
    fun hu => hn (h.linear hz hu.1 hu.2)
  refine ⟨by omega,?_⟩
  rintro H ⟨U,rfl⟩ ⟨W,rfl⟩
  have h₀ : H ≠ 0 := by
    intro he
    have hh := h.1 0
    simp [he] at hh
  by_cases hd : H.natDegree = 0
  · have hc : H.coeff 0 ≠ 0 := fun h' => h₀ ((eq_C_of_natDegree_eq_zero hd).trans
      (by rw [h',map_zero]))
    rw [eq_C_of_natDegree_eq_zero hd]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hl (A : F[X]) (ha : (H*A).natDegree ≤ 2) : A.natDegree ≤ 1 := by
    by_cases hA : A = 0
    · simp [hA]
    rw [natDegree_mul h₀ hA] at ha
    omega
  exact False.elim (hn (h.cancel.linear hz (hl _ hp) (hl _ hq)))

end Septic
