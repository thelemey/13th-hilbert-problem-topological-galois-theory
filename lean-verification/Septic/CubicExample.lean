import Septic.CubicEvaluation

/-! Записка 42, §7. На одном допустимом шаге степени три
условие (5) выполняется для элемента самого поля базы этого шага. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {a b c s : Ω} {x : Label → Ω}

theorem oriented_algebraic (h : AlgebraicIndependent k ![a,b,c])
    (ht : Algebra.trdeg k Ω = 3) (x : Label → Ω) :
    Algebra.IsAlgebraic (orientedBase k a b c x) Ω := by
  let B := orientedBase k a b c x
  have hb : IsTranscendenceBasis k ![a,b,c] :=
    h.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])
  letI := hb.isAlgebraic
  have he : Algebra.adjoin k (Set.range ![a,b,c]) ≤ B.toSubalgebra :=
    (algebra_adjoin_le_adjoin k _).trans (coeff_le_oriented k a b c x)
  exact ⟨fun z => IsAlgebraic.tower_top_of_subalgebra_le he
    (Algebra.IsAlgebraic.isAlgebraic z)⟩

theorem cube_step (K : IntermediateField k Ω) (hc : c ∈ K) (hs : s^3 = c) :
    Step K (K⟮s⟯.restrictScalars k) := by
  let R := k⟮c⟯
  have hh : Algebra.trdeg k R < 3 := by
    have hu := trdeg_generators k ![c]
    have hr : Set.range ![c] = {c} := by ext z; simp [eq_comm]
    rw [hr,Cardinal.mk_fin] at hu
    exact hu.trans_lt (by norm_num)
  let c' : R := ⟨c,mem_adjoin_simple_self k c⟩
  have hi : IsIntegral R s := by
    refine ⟨X^3 - C c', monic_X_pow_sub_C _ (by decide),?_⟩
    change aeval s (X^3 - C c') = 0
    simp only [map_sub,map_pow,aeval_X,aeval_C,hs]
    exact sub_self _
  exact ⟨R,adjoin_simple_le_iff.mpr hc,hh,s,hi.isAlgebraic,restrictScalars_adjoin_eq_sup k K {s}⟩

theorem cubic_example [CharZero k] [CharZero Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let B := orientedBase k a b c x
    letI := oriented_algebraic h ht x
    ∃ s : Ω, s^3 = c ∧ Module.finrank B B⟮s⟯ = 3 ∧ Step B (B⟮s⟯.restrictScalars k) ∧
      a+b*s+s^2 ∈ B⟮s⟯ ∧ Function.Injective (derivativeEval k B (a+b*s+s^2)) := by
  intro B
  letI := oriented_algebraic h ht x
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 3)
  obtain ⟨_,hd,hf⟩ := cube_degree h hx ht hs
  have hm (i : Fin 3) : ![a,b,c] i ∈ B :=
    coeff_le_oriented k a b c x (subset_adjoin k _ (Set.mem_range_self i))
  have hs' := mem_adjoin_simple_self B s
  refine ⟨s,hs,hf,cube_step B (hm 2) hs,?_,cubic_injective hd hs ht h
    ⟨⟨a,hm 0⟩,rfl⟩ ⟨⟨b,hm 1⟩,rfl⟩ ⟨⟨c,hm 2⟩,rfl⟩⟩
  have hv (i : Fin 3) : ![a,b,c] i ∈ B⟮s⟯ := B⟮s⟯.algebraMap_mem ⟨_,hm i⟩
  exact add_mem (add_mem (hv 0) (mul_mem (hv 1) hs')) (pow_mem hs' 2)

end Septic
