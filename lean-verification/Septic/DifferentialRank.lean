import Septic.ProjectorCriterion
import Septic.CurveShift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 41, §§1–2. Ранг семи дифференциалов измеряется на
любой заранее выбранной тройке в силу тройной транзитивности. -/
namespace Septic
open Module Submodule
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

noncomputable abbrev diffSpan (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  Submodule.span M (Set.range (KaehlerDifferential.D k M ∘ y))

noncomputable def diffRank (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  finrank M (diffSpan k y)

instance diffSpan_finite (k : Type) [Field k] [Algebra k M] (y : Label → M) :
    Module.Finite M (diffSpan k y) := Module.Finite.span_of_finite M (Set.finite_range _)

theorem diff_mem (k : Type) [Field k] [Algebra k M] (y : Label → M) (i : Label) :
    KaehlerDifferential.D k M (y i) ∈ diffSpan k y := subset_span ⟨i,rfl⟩

theorem wedge_ne_iff_linear (k : Type) [Field k] [Algebra k M] {n : ℕ} (v : Fin n → M) :
    wedge k v ≠ 0 ↔ LinearIndependent M (KaehlerDifferential.D k M ∘ v) := by
  constructor
  · intro hn
    by_contra h
    exact hn ((exteriorPower.ιMulti M n).map_linearDependent _ h)
  · intro hi
    obtain ⟨l,hl⟩ := dual_of_independent hi
    exact (wedge_ne_iff_coordinates k v).mpr
      ⟨fun j => (l j).compDer (KaehlerDifferential.D k M),hl⟩

theorem rank_three_iff [CharZero M] (h : Realizes k y) (u : Triple) :
    3 ≤ diffRank k y ↔ wedge k (y ∘ u) ≠ 0 := by
  let v := KaehlerDifferential.D k M ∘ y
  classical
  constructor
  · intro hr
    obtain ⟨ι,f,hf,hs,hi⟩ := exists_linearIndependent' M v
    letI := Fintype.ofInjective f hf
    have hc : Fintype.card (Fin 3) ≤ Fintype.card ι := by
      rw [Fintype.card_fin,← finrank_span_eq_card hi,hs]
      exact hr
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let t : Triple := ⟨f ∘ e,hf.comp e.injective⟩
    rw [wedge_ne_iff_independent,triple_independence h u t,← wedge_ne_iff_independent,
      wedge_ne_iff_linear]
    exact hi.comp e e.injective
  · intro hn
    have hi := (wedge_ne_iff_linear k _).mp hn
    have he : span M (Set.range (KaehlerDifferential.D k M ∘ (y ∘ u))) ≤ diffSpan k y :=
      span_le.mpr (by rintro _ ⟨i,rfl⟩; exact diff_mem k y (u i))
    have hh := Submodule.finrank_mono he
    rw [finrank_span_eq_card hi,Fintype.card_fin] at hh
    exact hh

end Septic
