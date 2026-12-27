import Septic.CriticalAlgebraic
import Septic.SquareOrbit
import Septic.TensorPair
import Septic.SepticGroup

/-! Записка 44, §9. Условие сохранения всех чётных перестановок
при присоединении пары параметров. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p q : Ω} {x : Label → Ω}

def PairAction (k : Type) [Field k] [Algebra k Ω] (x : Label → Ω) (p q : Ω) : Prop :=
  ∀ g : A7, ∃ σ : Ω ≃ₐ[k] Ω, σ p = p ∧ σ q = q ∧ ∀ i, σ (x i) = x (g • i)

theorem PairAction.injective (h : PairAction k x p q) (hx : Function.Injective x)
    (hp : p-q ≠ 0) (hq : ∀ i, x i-q ≠ 0) : Function.Injective (criticalImage p q x) := by
  have hr : Realizes k (moving p q ∘ x) := by
    intro g
    obtain ⟨σ,hu,hv,he⟩ := h g
    refine ⟨σ,fun i => ?_⟩
    simp only [Function.comp_apply,moving,map_div₀,map_sub,hu,hv,he]
  exact square_injective hr (moving_injective hx hp hq)

theorem initial_pair_action [IsAlgClosed Ω] [CharZero Ω] {a b c : Ω}
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (v w : k) :
    PairAction k x (algebraMap k Ω v) (algebraMap k Ω w) := by
  intro g
  obtain ⟨σ,_,hs⟩ := even_motion hi hx ht g.property
  exact ⟨σ,σ.commutes v,σ.commutes w,hs⟩

theorem PairAction.restrict {F : Type} [Field F] [Algebra F Ω] [Algebra F k] [IsScalarTower F k Ω]
    (h : PairAction k x p q) : PairAction F x p q := by
  intro g
  obtain ⟨σ,hp,hq,hx⟩ := h g
  exact ⟨σ.restrictScalars F,hp,hq,hx⟩

end Septic
