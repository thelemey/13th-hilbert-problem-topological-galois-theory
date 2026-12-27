import Septic.HamiltonTangent
import Septic.RationalOrder

/-! Записка 46. Если две проективно эквивалентные семёрки имеют
различные вычеты, проектирование меняет скорости с общим
по всем меткам множителем по абсолютной величине. -/
namespace Septic
open Finset
open scoped WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {A X : Label → M} {a b c d : M}
    {i j : Label} {δ : Derivation F M M}

theorem GraphEq.weights (he : GraphEq A X a b c d) (hd : a*d-b*c ≠ 0)
    (ht : SeparatedValues v A) (hx : SeparatedValues v X) :
    (∀ i, v (a-c*X i) ≠ 0) ∧ ∀ i j, v (a-c*X i) = v (a-c*X j) := by
  have hn (i) : v (a-c*X i) ≠ 0 := by
    refine val_ne_zero v fun h => hd ?_
    linear_combination (c*A i+d)*h + c*(he i)
  have hh (i j) (hi : i ≠ j) : v (a-c*X i)*v (a-c*X j) = v (a*d-b*c) := by
    have hu : (a-c*X i)*(a-c*X j)*(A i-A j) = (a*d-b*c)*(X i-X j) := by
      linear_combination -(a-c*X j)*(he i)+(a-c*X i)*(he j)
    have hv := congrArg v hu
    rwa [map_mul,map_mul,map_mul,ht i j hi,hx i j hi,mul_one,mul_one] at hv
  refine ⟨hn,fun i j => ?_⟩
  have hw : ∀ i j : Label, ∃ l, i ≠ l ∧ j ≠ l := by decide
  obtain ⟨l,hl,hl'⟩ := hw i j
  exact mul_right_cancel₀ (hn l) ((hh i l hl).trans (hh j l hl').symm)

theorem Hamilton.dominant [CharZero M] (h : Hamilton X) (hp : ProjectivePair A X)
    (ht : SeparatedValues v A) (hx : SeparatedValues v X) (hu : ∀ j, v (X j) ≤ 1)
    (hi : v (δ (A i)) ≠ 0) (hj : ∀ j, j ≠ i → v (δ (A j)) < v (δ (A i))) :
    v (X i) < 1 := by
  obtain ⟨a,b,c,d,hd,he⟩ := hp
  obtain ⟨hn,hh⟩ := he.weights hd ht hx
  refine (hu i).eq_or_lt.resolve_left fun hi' => ?_
  let f (j : Label) := X j * (a-c*X j)^2 * δ (A j)
  have hm : v (f i) ≠ 0 := by
    rw [show f i = X i * (a-c*X i)^2 * δ (A i) from rfl,map_mul,map_mul,map_pow,hi',one_mul]
    exact mul_ne_zero (pow_ne_zero _ (hn i)) hi
  have hs : v (∑ j, f j) = v (f i) := by
    refine v.map_sum_eq_of_lt (mem_univ _) hm ?_
    intro j h'
    have hne : j ≠ i := by
      intro e
      subst j
      simp at h'
    simp only [f,map_mul,map_pow,hi',hh j i,one_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (WithZero.zero_le _) (hu j)) (WithZero.zero_le _))
    exact mul_lt_mul_of_pos_left (hj j hne) (lt_of_le_of_ne (WithZero.zero_le _)
      (pow_ne_zero _ (hn i)).symm)
  exact hm (hs.symm.trans ((congrArg v (h.tangent δ he)).trans (map_zero v)))

end Septic
