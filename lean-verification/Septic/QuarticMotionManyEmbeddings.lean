import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Normal.Basic

/-! Записка 62. §9. Расщепление всех минимальных многочленов из полного набора вложений. -/
namespace Septic.QuarticMotion
open Function IntermediateField Module Polynomial
open scoped Classical
variable {L M N I : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    [FiniteDimensional L M] [Algebra.IsSeparable L M] [Finite I]

theorem many_embeddings (φ : I → M →ₐ[L] N) (hin : Injective φ)
    (hd : finrank L M ≤ Nat.card I) (x : M) : (minpoly L x).Splits (algebraMap L N) := by
  obtain ⟨u,hu⟩ := Field.exists_primitive_element L M
  have he : Injective (fun i => φ i u) := by
    intro i j hij
    apply hin
    have hh : (φ i).comp (adjoin L {u}).val = (φ j).comp (adjoin L {u}).val := by
      apply adjoin_algHom_ext
      rintro y (rfl : y = u)
      exact hij
    apply AlgHom.ext
    intro y
    have hy : y ∈ adjoin L {u} := by rw [hu]; exact mem_top
    exact DFunLike.congr_fun hh ⟨y,hy⟩
  have hs : (minpoly L u).Splits (algebraMap L N) := by
    rw [← splits_id_iff_splits,splits_iff_card_roots]
    apply le_antisymm (Polynomial.card_roots' _)
    rw [natDegree_map,(Field.primitive_element_iff_minpoly_natDegree_eq L u).mp hu]
    let r := ((minpoly L u).map (algebraMap L N)).roots
    have hr (i : I) : φ i u ∈ r.toFinset := by
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero_of_finite L u)),IsRoot.def,
        eval_map,← aeval_def,aeval_algHom_apply,minpoly.aeval,map_zero]
    letI := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at hd
    exact hd.trans ((Fintype.card_le_of_injective (fun i => (⟨φ i u,hr i⟩ : r.toFinset))
      (fun i j h => he (congrArg Subtype.val h))).trans
        ((Fintype.card_coe r.toFinset).le.trans (Multiset.toFinset_card_le _)))
  apply splits_of_mem_adjoin L M (S:={u})
  · rintro y (rfl : y = u)
    exact ⟨IsIntegral.of_finite _ _,hs⟩
  rw [hu]
  exact mem_top

end Septic.QuarticMotion
