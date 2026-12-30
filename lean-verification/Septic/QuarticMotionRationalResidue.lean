import Septic.QuarticMotionJet
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Записка 62. §8. Независимые вычеты дают коэффициентное поле внутри исходного поля. -/
namespace Septic.QuarticMotion
open IntermediateField MvPolynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    [Algebra k (Resid V)] {I : Type} {x : I → M} {y : I → Resid V}

theorem reduce_polynomial (hb : OverBase V (algebraMap k (Resid V)))
    (hr : ∀ i, Reduces V (x i) (y i)) (p : MvPolynomial I k) :
    Reduces V (aeval x p) (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C];exact hb a
  | add p q hp hq => rw [map_add,map_add];exact hp.add hq
  | mul_X p i hp => rw [map_mul,map_mul,aeval_X,aeval_X];exact hp.mul (hr i)

theorem rational_finite (hb : OverBase V (algebraMap k (Resid V)))
    (hr : ∀ i, Reduces V (x i) (y i)) (hi : AlgebraicIndependent k y)
    {z : M} (hz : z ∈ adjoin k (Set.range x)) :
    ∃ t ∈ adjoin k (Set.range y), Reduces V z t := by
  obtain ⟨a,ha,b,hb',rfl⟩ := mem_adjoin_iff_div.mp hz
  by_cases hn : b = 0
  · rw [hn,div_zero]
    exact ⟨0,zero_mem _,Reduces.zero V⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb'
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb'
  have hu : aeval y q ≠ 0 := by
    intro he
    have hh := algebraicIndependent_iff_injective_aeval.mp hi
    have hq : q = 0 := hh (he.trans (map_zero _).symm)
    exact hn (hq ▸ map_zero _)
  have he (f : MvPolynomial I k) : aeval y f ∈ adjoin k (Set.range y) := by
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f,rfl⟩
  exact ⟨_,div_mem (he p) (he q),(reduce_polynomial hb hr p).div (reduce_polynomial hb hr q) hu⟩

end Septic.QuarticMotion
