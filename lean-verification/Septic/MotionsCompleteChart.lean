import Septic.MotionsFrameField

/-! Записка 61. §8. Конечная нормировка с исходным полем двойных отношений одновременно на всех требуемых слоях. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

open IntermediateField
theorem Family.complete_chart [CharZero M] [Infinite k] (h : Family k n m f)
    (hc : IsCoprime P Q) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (ha : Frame x P Q i j l) :
    let V := AlgebraicClosure M
    let s := Set.range (algebraMap M V ∘ x) ∪ fibers n (f.map (algebraMap M V))
    let A := chart x P Q i j l
    let B := chart x P Q l j i
    ∃ p : k, let G := avoid (algebraMap k M p) A B
      IsCoprime B G ∧ B.natDegree ≤ G.natDegree ∧ G.natDegree ≤ d ∧
      (∀ u ∈ s, aeval u G ≠ 0) ∧
      adjoin k (Set.range (ratio x B G)) = adjoin k (Set.range (allRatios x P Q)) := by
  intro V s A B
  obtain ⟨p,hp',hd⟩ := constant_chart k (h.finite_union (Ω:=V) x) (ha.coprime hc) ha.nonzero
  let G := avoid (algebraMap k M p) A B
  refine ⟨p,avoid_coprime (ha.coprime hc) _,hd,avoid_degree (chart_degree x hp hq _ _ _)
    (chart_degree x hp hq _ _ _) _,hp',?_⟩
  have hh (u) : values x G u ≠ 0 := by
    intro he
    apply hp' _ (Or.inl (Set.mem_range_self u))
    change aeval (algebraMap M V (x u)) G = 0
    rw [aeval_def,eval₂_at_apply,show eval (x u) G = 0 from he,map_zero]
  let T := adjoin k (Set.range (allRatios x P Q))
  have hm (u) : ratio x A B u ∈ T := by
    rw [show ratio x A B = _ from chart_ratio x P Q i j l]
    exact subset_adjoin _ _ ⟨(i,j,l,u),rfl⟩
  apply le_antisymm
  · exact adjoin_le_iff.mpr (by rintro _ ⟨u,rfl⟩;exact avoid_mem hm p u)
  apply adjoin_le_iff.mpr
  rintro _ ⟨v,rfl⟩
  have ht (u) : ratio x B G u ∈ adjoin k (Set.range (ratio x B G)) :=
    subset_adjoin _ _ (Set.mem_range_self u)
  have he := finite_ratios_mem hh ht v
  unfold G at he
  rw [ratios_avoid,show allRatios x A B = _ from ha.same] at he
  exact he

end Septic.Motions
