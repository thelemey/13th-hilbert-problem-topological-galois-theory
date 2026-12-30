import Septic.PriceCutIndependent
import Septic.PriceSecantPrimitive
import Septic.FiniteGeneration
import Septic.CurveSupport

/-! Записка 58. §8. Конечность и примитивность поля инцидентности над полем гиперплоскости. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {f : Fin n → U} {t : Fin n → M} {q : Fin n}

open Cardinal

theorem joined_cut {P : IntermediateField k M}
    (hm : adjoin U (Set.range t) = ⊤) (ht : ∀ i, t i ∈ P) :
    U ⊔ P = ⊤ := by
  have he : U ⊔ adjoin k (Set.range t) = ⊤ := by
    rw [← restrictScalars_adjoin_eq_sup,hm,restrictScalars_top]
  apply top_le_iff.mp
  rw [← he]
  exact sup_le_sup_left (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩;exact ht i)) _

theorem cut_finite (hc : CurveField k U)
    (ht : AlgebraicIndependent U t) (hm : adjoin U (Set.range t) = ⊤)
    (hi : AlgebraicIndependent k (cutCoords t f)) :
    FiniteDimensional (adjoin k (Set.range (cutCoords t f))) M := by
  have ht' : Algebra.IsAlgebraic (adjoin U (Set.range t)) M :=
    ⟨fun z => algebraic_mem_of (show z ∈ adjoin U (Set.range t) by rw [hm];trivial)⟩
  have hb : IsTranscendenceBasis U t :=
    ht.isTranscendenceBasis_iff_isAlgebraic.mpr
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ht')
  have hd : Algebra.trdeg k M ≤ #(Fin (n+1)) := by
    rw [← trdeg_add_eq k U (A:=M),hc.trdeg,← hb.cardinalMk_eq_trdeg,mk_fin,mk_fin,
      Nat.cast_add,Nat.cast_one,add_comm]
  letI := (hi.isTranscendenceBasis_of_trdeg_le_of_finite hd).isAlgebraic_field
  apply finite_of_fg_of_isAlgebraic
  apply fg_over
  have hu : U.FG := by
    obtain ⟨s,hs,he⟩ := fg_def.mp hc.fg
    exact fg_def.mpr ⟨Subtype.val '' s,hs.image _,by rw [← lift_adjoin,he,lift_top]⟩
  rw [← joined_cut (P:=adjoin k (Set.range t)) hm
    (fun i => subset_adjoin _ _ (Set.mem_range_self i))]
  exact fg_sup hu (fg_adjoin_of_finite (Set.finite_range _))

theorem cut_composite (f : Fin n → U) (hm : adjoin U (Set.range t) = ⊤) :
    adjoin (adjoin k (Set.range (cutCoords t f))) (U : Set M) = ⊤ := by
  have ht (i) : t i ∈ adjoin k (Set.range (cutCoords t f)) :=
    subset_adjoin _ _ ⟨i.succ,by simp [cutCoords]⟩
  apply restrictScalars_injective k
  rw [restrictScalars_adjoin_eq_sup,adjoin_self,sup_comm,joined_cut hm ht,restrictScalars_top]

theorem cut_primitive [IsAlgClosed k] [CharZero M]
    (hc : CurveField k U) (ht : AlgebraicIndependent U t) (hm : adjoin U (Set.range t) = ⊤)
    (hg : adjoin k (Set.range f) = ⊤) (ha : Transcendental k (f q)) :
    NoMiddle (adjoin k (Set.range (cutCoords t f))) M := by
  letI := cut_finite hc ht hm (cut_independent ht ha)
  letI : FiniteDimensional k⟮f q⟯ U := finite_parameter hc.fg hc.trdeg ha
  exact generic_primitive (f:=f) ht hm (q:=q) (Algebra.IsAlgebraic.of_finite k⟮f q⟯ U) hg
    (fun i => subset_adjoin _ _ ⟨i.succ,by simp [cutCoords]⟩)
    (subset_adjoin _ _ ⟨0,by simp [cutCoords]⟩)

end Septic.Price
