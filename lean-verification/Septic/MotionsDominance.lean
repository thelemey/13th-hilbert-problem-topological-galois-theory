import Septic.MotionsCoefficientBound
import Septic.MotionsRealize
import Septic.MotionsInvariantClass

/-! Записка 61. §6. Доминантность отображения на пространство аффинных классов и независимость ранга от карты. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

theorem chart_bound {y : Fin n → E} (k : Type) [Field k] [Algebra k E] (hj : y j ≠ y i) :
    affRank k y i j ≤ n-2 := by
  have hn : i ≠ j := fun h => hj (congrArg y h.symm)
  have he : ({i,j} : Finset (Fin n)).card = 2 := by simp [hn]
  rw [← he]
  apply free_entries
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact Or.inl (by rw [normed,sub_self,zero_div])
  exact Or.inr (by rw [normed,div_self (sub_ne_zero.mpr hj)])

theorem other_chart {y : Fin n → E} (k : Type) [Field k] [Algebra k E] {u v : Fin n}
    (hj : y j ≠ y i) (hv : y v ≠ y u) :
    affRank k y i j = affRank k y u v := by
  have hh : adjoin k (Set.range (normed y i j)) = adjoin k (Set.range (normed y u v)) := by
    apply le_antisymm
    · have he := normed_le k (normed y u v) i j
      rwa [show normed (normed y u v) i j = normed y i j from funext (renormalize hv i j)] at he
    have he := normed_le k (normed y i j) u v
    rwa [show normed (normed y i j) u v = normed y u v from funext (renormalize hj u v)] at he
  unfold affRank rank
  rw [hh]

theorem Family.dominance [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) (hl : P.natDegree < n) (hr : n-1-P.natDegree ≤ m)
    (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤)
    (ht : Algebra.trdeg L E = (↑(P.natDegree-1) : Cardinal)) :
    affRank k (values (algebraMap L E ∘ x) P) i j = n-2 ∧
    (affRank k (values (algebraMap L E ∘ x) P) i j : Cardinal) =
      Algebra.trdeg L E + (min m (n-1-P.natDegree) : ℕ) := by
  have hh := h.coefficient_bound hi hx hp hl hm hc hj hg
  rw [ht,min_eq_right hr,← Nat.cast_add,show P.natDegree-1+(n-1-P.natDegree) = n-2 by omega,
    Nat.cast_le] at hh
  have he := le_antisymm (chart_bound k hj) hh
  exact ⟨he,by rw [he,ht,min_eq_right hr,← Nat.cast_add,Nat.cast_inj];omega⟩

end Septic.Motions
