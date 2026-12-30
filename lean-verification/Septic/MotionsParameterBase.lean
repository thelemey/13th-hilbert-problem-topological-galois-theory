import Septic.MotionsTheoremOne

/-! Записка 61. §6. Перенос независимых над полем корней параметров в поле констант. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {n m : ℕ} {f : L[X]} {P : E[X]}
    {ι : Type} {v : ι → E} {x : Fin n → L} {i j : Fin n}

theorem independent_trdeg (hv : AlgebraicIndependent k v) :
    Algebra.trdeg k (adjoin k (Set.range v)) = #ι := by
  let T := adjoin k (Set.range v)
  let a (i : ι) : T := ⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩
  have ha : AlgebraicIndependent k a := AlgebraicIndependent.of_comp T.val hv
  exact le_antisymm (trdeg_generators k v) ha.cardinalMk_le_trdeg

theorem independent_over_base {a : Fin m → L} (ha : AlgebraicIndependent k a)
    (hv : AlgebraicIndependent L v) :
    AlgebraicIndependent (adjoin k (Set.range v)) (algebraMap L E ∘ a) := by
  have he := ha.sumElim_comp hv
  have hh : AlgebraicIndependent k (Sum.elim (algebraMap L E ∘ a) v) := by
    have hu : Sum.elim (algebraMap L E ∘ a) v =
        Sum.elim v (algebraMap L E ∘ a) ∘ Equiv.sumComm (Fin m) ι := by
      funext i;cases i <;> rfl
    rw [hu]
    exact he.comp _ (Equiv.sumComm _ _).injective
  exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hh).2

theorem Family.parameter_base [Finite ι] (h : Family k n m f)
    (hv : IsTranscendenceBasis L v) :
    Family (adjoin k (Set.range v)) n m (f.map (algebraMap L E)) := by
  let T := adjoin k (Set.range v)
  refine ⟨h.pos,h.lt,?_,?_,?_⟩
  · rw [coeff_map,h.base,map_one]
  · intro j hj
    rw [coeff_map,h.top j hj]
    split <;> simp
  have he : parameters (f.map (algebraMap L E)) m = algebraMap L E ∘ parameters f m :=
    by funext l;rw [parameters,coeff_map];rfl
  rw [he]
  apply (independent_over_base h.basis.1 hv.1).isTranscendenceBasis_of_trdeg_le_of_finite
  apply (add_le_add_iff_of_lt_aleph0 (mk_lt_aleph0 (α:=ι))).mp
  have hh : Algebra.trdeg k T = #ι := independent_trdeg (hv.1.restrictScalars
    (algebraMap k L).injective)
  rw [add_comm _ (#ι),← hh,trdeg_add_eq,hh,h.basis.cardinalMk_eq_trdeg,hv.cardinalMk_eq_trdeg,
    trdeg_add_eq]

end Septic.Motions
