import Septic.MotionsInvariantPair
import Septic.MotionsCoefficientBound

/-! Записка 61. §6. Выбор инвариантного пучка в каждой карте при нетривиальном относительном параметре. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {n m : ℕ} {f : L[X]} {P : E[X]}
    {ι : Type} {v : ι → E} {x : Fin n → L} {i j : Fin n}

variable {G : Type} [Group G] [Finite G] {ρ : G →* (E ≃ₐ[k] E)}

theorem Family.invariant_chart [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) (hl : P.natDegree+1 < n) (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤) (he : ¬ Algebra.IsAlgebraic L E)
    (hs : ∀ g l, ∃ u, ρ g (algebraMap L E (x l)) = algebraMap L E (x u))
    (hf : ∀ g, P.map (ρ g).toRingEquiv.toRingHom = P) :
    let D := adjoin k (Set.range (normed (values (algebraMap L E ∘ x) P) i j))
    ∃ a ∈ D, ∃ b ∈ D, (∀ g, ρ g a = a) ∧ (∀ g, ρ g b = b) ∧
      Transcendental L a ∧ AlgebraicIndependent k ![a,b] := by
  intro D
  apply fixed_pair (ρ:=ρ) _ _ he
  · have hh := h.two_on_image hi hx hp hl hm hc hj hg he
    unfold affRank at hh
    rw [← Nat.cast_le (α:=Cardinal),cast_rank] at hh
    simpa using hh
  · apply class_stable hj
    intro g l
    obtain ⟨u,hu⟩ := hs g l
    refine ⟨u,?_⟩
    change (ρ g).toRingEquiv.toRingHom (eval (algebraMap L E (x l)) P) =
      eval (algebraMap L E (x u)) P
    rw [← eval₂_at_apply,eval₂_eq_eval_map,hf]
    exact congrArg (fun z => eval z P) hu
  · apply top_le_iff.mp
    rw [← hg,← chart_field hi hp (by omega) hm hc hj]
    exact adjoin.mono _ _ _ (subset_adjoin k _)

end Septic.Motions
