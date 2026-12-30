import Septic.MotionsRelativeRank

/-! Записка 61. §6. Дополнительные параметры подстановки повышают оценку ранга на их относительную размерность. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {n m : ℕ} {f : L[X]} {P : E[X]}
    {ι : Type} {v : ι → E} {x : Fin n → L} {i j : Fin n}

theorem Family.relative_estimate [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : Algebra.IsAlgebraic
      (adjoin L (Set.range (normed (values (algebraMap L E ∘ x) P) i j))) E) :
    Algebra.trdeg L E + (min m (n-1-P.natDegree) : ℕ) ≤
      (affRank k (values (algebraMap L E ∘ x) P) i j : Cardinal) := by
  let y := values (algebraMap L E ∘ x) P
  obtain ⟨S,_,hb,he⟩ := relative_rank k L (normed y i j)
  have hr (l : Fin n) : eval ((algebraMap L E ∘ x) l) (f.map (algebraMap L E)) = 0 := by
    rw [Function.comp_apply,eval_map,eval₂_at_apply,hx,map_zero]
  have hl := ((h.parameter_base hb).theorem_one
    ((algebraMap L E).injective.comp hi) hr hp hj).1
  unfold affRank
  rw [he]
  exact add_le_add le_rfl (Nat.cast_le.mpr hl)

end Septic.Motions
