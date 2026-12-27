import Septic.RankShift

/-! Записка 41, §4. Внешний параметр и непостоянный элемент поля
кривой дополняются до независимой тройки одной из трёх координат. -/
namespace Septic
open Module IntermediateField
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {u h : M}

theorem pair_with_external [IsAlgClosed k] {D : IntermediateField k M}
    (hu : u ∈ D) (hne : u ∉ (⊥ : IntermediateField k M)) (hh : Transcendental D h) :
    AlgebraicIndependent k ![h,u] := by
  have ht : Transcendental k u := by
    intro he
    have hm := mem_algebraicClosure_iff.mpr he
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hm
    exact hne hm
  have hl : Algebra.adjoin k (Set.range ![u]) ≤ D.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    exact hu
  have hi := ((algebraicIndependent_iff_transcendental.mpr ht).option_iff_transcendental h).mpr
    (fun he => hh (IsAlgebraic.tower_top_of_subalgebra_le hl he))
  have he : ![h,u] = (fun o : Option (Fin 1) => o.elim h ![u]) ∘ (finSuccEquiv 1) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact hi.comp _ (finSuccEquiv 1).injective

theorem choose_third [CharZero M] {b : Fin 3 → M} (hb : IsTranscendenceBasis k b)
    (hi : AlgebraicIndependent k ![h,u]) :
    ∃ i, b i ≠ 0 ∧ wedge k ![u,b i,h] ≠ 0 := by
  let d := KaehlerDifferential.D k M
  let v := d ∘ ![h,u]
  have hv : LinearIndependent M v :=
    (wedge_ne_iff_linear k _).mp ((wedge_ne_iff_independent k _).mpr hi)
  have he : ∃ i, d (b i) ∉ Submodule.span M (Set.range v) := by
    by_contra! hmem
    have ht : Submodule.span M (Set.range v) = ⊤ := by
      apply top_le_iff.mp
      rw [← differentials_span hb]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hmem i)
    obtain ⟨B,_⟩ := differential_basis hb
    have hf := finrank_span_eq_card hv
    rw [ht,finrank_top,finrank_eq_card_basis B,Fintype.card_fin,Fintype.card_fin] at hf
    exact (by decide : (3 : ℕ) ≠ 2) hf
  obtain ⟨i,hn⟩ := he
  refine ⟨i,hb.1.ne_zero i,(wedge_ne_iff_linear k _).mpr ?_⟩
  let f : Fin 3 → Fin 3 := ![2,0,1]
  have hf : Function.Injective f := by unfold f; decide
  have heq : d ∘ ![u,b i,h] = (Fin.cons (d (b i)) v : Fin 3 → _) ∘ f := by
    funext j
    fin_cases j <;> rfl
  rw [show KaehlerDifferential.D k M = d from rfl,heq]
  exact (hv.fin_cons hn).comp f hf

end Septic
