import Septic.CurveIndexSurfaceFreeColumn

/-! Записка 04. §7. Обмен независимых параметров базы и координат точки на конусе. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical
variable {F k M I P : Type} [Field F] [Field k] [Field M] [Algebra F k] [Algebra k M]
    [Algebra F M] [IsScalarTower F k M] {D : IntermediateField F M} {x : I → M}

theorem independent_swap [Finite I] {q : I → k} (hq : AlgebraicIndependent F q)
    (hx : AlgebraicIndependent k x) (hm : ∀ i, x i ∈ D)
    (hd : Algebra.trdeg F D ≤ #I) :
    AlgebraicIndependent D (algebraMap k M ∘ q) := by
  let a := Sum.elim x (algebraMap k M ∘ q)
  let T := adjoin D (Set.range (algebraMap k M ∘ q))
  have he (i) : a i ∈ T := by
    cases i with
    | inl l => exact T.algebraMap_mem (⟨_,hm l⟩ : D)
    | inr l => exact subset_adjoin D _ (Set.mem_range_self l)
  let b (i) : T := ⟨_,he i⟩
  have hb : AlgebraicIndependent F b :=
    AlgebraicIndependent.of_comp (T.restrictScalars F).val (hq.sumElim_comp hx)
  have hh := hb.cardinalMk_le_trdeg
  rw [mk_sum,lift_id,← trdeg_add_eq F D (A:=T)] at hh
  have hu := hh.trans (add_le_add_right hd (Algebra.trdeg D T))
  rw [add_comm (#I) (Algebra.trdeg D T)] at hu
  exact independent_by_size ((add_le_add_iff_of_lt_aleph0 mk_lt_aleph0).mp hu)

omit [Algebra F k] [Algebra k M] [IsScalarTower F k M] in
theorem independent_exchange {b : P → M}
    (hx : AlgebraicIndependent F x) (hm : ∀ i, x i ∈ D) (hb : AlgebraicIndependent D b) :
    AlgebraicIndependent (adjoin F (Set.range b)) x := by
  have hs : Set.range x ⊆ Set.range (algebraMap D M) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hm i⟩,rfl⟩
  have hh := (hx.sumElim_of_tower hs hb).comp (Equiv.sumComm I P) (Equiv.sumComm I P).injective
  have he : Sum.elim b x ∘ (Equiv.sumComm I P) = Sum.elim x b := by
    funext l
    cases l <;> rfl
  rw [he] at hh
  exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hh).2

end Septic.CurveIndex
