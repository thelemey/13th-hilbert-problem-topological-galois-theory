import Septic.HasseFirstOrder
import Septic.HasseTangent
import Septic.HasseOrdering

/-! Записка 55. §2, лемма 2. Полный ранг якобиана для любых упорядоченных корней на обеих картах. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    {a b : k} {u : Label → k}

theorem ordered_regular (he : sevenPolynomial u = family a) :
    Linearizes vertical a (direction a) ∧ FullRank (direction a) u := by
  refine ⟨first_order_finite a,?_⟩
  have hd : (direction a).natDegree ≤ 6 := by unfold direction; compute_degree!
  by_cases hi : Function.Injective u
  · exact simple_rank hd hi
  obtain ⟨i,j,hh,hij⟩ := Function.not_injective_iff.mp hi
  obtain ⟨hn,hs⟩ := isolated he hij hh
  exact branch_rank hd hij hh (by rwa [direction_eval]) hs

omit [IsAlgClosed k] in
theorem ordered_infinite (he : sevenPolynomial u = X^7+X) :
    Linearizes (verticalTop (k:=k)) 0 0 ∧ FullRank 0 u :=
  ⟨first_order_infinite,simple_rank (by simp) (distinct_top he)⟩

omit [CharP k 17] [IsAlgClosed k] in
theorem tangent_iff {P : k → k[X]} {q : k[X]} (h : Linearizes P a q)
    (u : Label → k) (v : k × (Label → k)) [Infinite k] :
    v ∈ LinearMap.ker (jacobian q u) ↔
      ∀ b, (derivative ((P b).comp (axis a v.1) - movingProduct u v.2 b)).eval 0 = 0 := by
  rw [LinearMap.mem_ker]
  simp only [h u v]
  exact ⟨fun he b => by rw [he,eval_zero],fun h => Polynomial.funext fun b => by rw [h,eval_zero]⟩

end Septic.HasseWitt
