import Septic.CriticalPreparation
import Septic.PairDisjoint
import Septic.HamiltonPreimage
import Septic.CubicExample

/-! Записка 44, предложение 5. Конечная подготовка с полной группой.
Поле подготовки задаётся явно через две критические точки p и q. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {a b c p q : Ω} {x : Label → Ω}

theorem moving_projective (hn : p-q ≠ 0) (hd : ∀ i, x i-q ≠ 0) :
    ProjectivePair x (moving p q ∘ x) := by
  refine ⟨1,-p,1,-q,?_,fun i => ?_⟩
  · convert hn using 1
    ring
  · simp only [Function.comp_apply,moving,one_mul,← sub_eq_add_neg]
    exact mul_div_cancel₀ _ (hd i)

def AttainedTwo (k : Type) [Field k] [Algebra k Ω] (a b c : Ω) (x : Label → Ω) : Prop :=
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  ∃ p q : Ω, FiniteDimensional K K⟮p,q⟯ ∧ K⟮p,q⟯ ⊓ L = ⊥ ∧
    p ≠ q ∧ (∀ i, x i ≠ q) ∧ Function.Injective (criticalImage p q x) ∧
    crossRank k (criticalImage p q x) = 2

variable [CharZero k] [CharZero Ω] [IsAlgClosed Ω]

theorem CriticalPair.attained (h : CriticalPair k x p q)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : AttainedTwo k a b c x := by
  obtain ⟨hn,hd,r,hr⟩ := h
  have he := r.injective hx.inj hn hd
  have hl := septic_square_bound hi hx ht (moving_projective hn hd) he
  let K := orientedBase k a b c x
  letI : Algebra.IsAlgebraic K Ω := oriented_algebraic hi ht x
  exact ⟨p,q,finiteDimensional_adjoin_pair
    (Algebra.IsAlgebraic.isAlgebraic (R := K) p).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := K) q).isIntegral,
    r.disjoint hi hx ht,sub_ne_zero.mp hn,fun i => sub_ne_zero.mp (hd i),he,
    le_antisymm hr hl⟩

theorem attained_over_four {F : Type} [Field F] [IsAlgClosed F] [Algebra F k] [Algebra F Ω]
    [IsScalarTower F k Ω] {v : Fin 4 → k} (hv : IsTranscendenceBasis F v)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : AttainedTwo k a b c x := by
  obtain ⟨_,_,h⟩ := critical_pair_exists hv hi hx ht
  exact h.attained hi hx ht

end Septic
