import Septic.QuadraticExtension
import Septic.ExactQuadratic

/-! Записка 44, следствие 4. Любая пара дробей с общим разделяющим
значением на семёрках ранга три и один имеет ровно две квадратичные
стрелки, если первая семёрка гамильтонова. -/
namespace Septic
open Polynomial
variable {k M F : Type} [Field k] [CharZero k] [Field M] [CharZero M] [Algebra k M]
    {x t z : Label → M} {a b c : M}

theorem shared_quad (ht : Function.Injective t) (hx : Function.Injective x)
    (hh : Hamilton x) (hr : 3 ≤ crossRank k x) (hl : crossRank k t ≤ 1)
    (hz : Function.Injective z) (hu : QuadMap x z) (hv : QuadMap t z) :
    ¬ ProjectivePair x z ∧ ¬ ProjectivePair t z ∧ 2 ≤ crossRank k z := by
  have hn : ¬ 2 ≤ crossRank k t := fun h =>
    (by norm_num : ¬(2 : Cardinal) ≤ 1) (h.trans hl)
  exact ⟨fun h => hn (quadratic_bound ht hx hh hr (.inr (hv.post h.symm))),
    fun h => hn (quadratic_bound ht hx hh hr (.inl (hu.post h.symm))),
    quadratic_bound hz hx hh hr (.inl hu)⟩

theorem two_or_three {r : Cardinal} (hl : 2 ≤ r) (hu : r ≤ 3) : r = 2 ∨ r = 3 := by
  rcases hu.eq_or_lt with h|h
  · exact .inr h
  left
  apply le_antisymm _ hl
  change r ≤ ((2 : ℕ) : Cardinal)
  rw [← Order.lt_succ_iff,Cardinal.succ_natCast]
  norm_num
  exact h

theorem septic_common_rank [Field F] [Algebra F M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k M = 3) (ht : Function.Injective t) (hl : crossRank k t ≤ 1)
    (hz : Function.Injective z) {P Q R S : F[X]}
    (hu : FractionValues P Q x z) (hv : FractionValues R S t z)
    (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hr : R.natDegree ≤ 2) (hs : S.natDegree ≤ 2) :
    (max P.natDegree Q.natDegree = 2 ∧ IsRelPrime P Q) ∧
    (max R.natDegree S.natDegree = 2 ∧ IsRelPrime R S) ∧
    (crossRank k z = 2 ∨ crossRank k z = 3) := by
  obtain ⟨hn,hn',hd⟩ := shared_quad ht hx.inj (septic_hamilton hx)
    (septic_crossRank hi hx hm).ge hl hz (hu.quad hp hq) (hv.quad hr hs)
  exact ⟨hu.exact_degree hz hn hp hq,hv.exact_degree hz hn' hr hs,
    two_or_three hd ((crossRank_le k z).trans hm.le)⟩

end Septic
