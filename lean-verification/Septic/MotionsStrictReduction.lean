import Septic.PlacesResidueDrop
import Septic.MotionsParameterBase

/-! Записка 61. §6. Строгое убывание размерности при нетривиальной специализации на подполе. -/
namespace Septic.Motions
open IntermediateField Cardinal HasseWitt Places
open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {V : ValuationSubring E} [Algebra k (Resid V)]
    {ι : Type} {x : ι → L} {y : ι → Resid V}

theorem field_trdeg_le {v : ι → E} {A : Subalgebra k E}
    (hl : Algebra.adjoin k (Set.range v) ≤ A) :
    Algebra.trdeg k (adjoin k (Set.range v)) ≤ Algebra.trdeg k A := by
  rw [← trdeg_add_eq k (Algebra.adjoin k (Set.range v)),
    trdeg_eq_zero (R:=Algebra.adjoin k (Set.range v)),add_zero]
  exact trdeg_le_of_injective (Subalgebra.inclusion hl) (Subalgebra.inclusion_injective hl)

theorem strict_reduction (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c))
    (hr : ∀ i, Reduces V (algebraMap L E (x i)) (y i)) (ht : Algebra.trdeg k L < ℵ₀)
    {t : L} (hn : t ≠ 0) (hz : Reduces V (algebraMap L E t) 0) :
    Algebra.trdeg k (adjoin k (Set.range y)) < Algebra.trdeg k L := by
  let W := restrictPlace L V
  have hm {a : L} {b : Resid V} (h : Reduces V (algebraMap L E a) b) : a ∈ W := by
    obtain ⟨z,hz',_⟩ := h
    change algebraMap L E a ∈ V
    rw [← hz']
    exact z.property
  have hc (c : k) : algebraMap k L c ∈ W := hm (b:=algebraMap k (Resid V) c)
    (by rw [← IsScalarTower.algebraMap_apply];exact hk c)
  letI : Algebra k W := ((algebraMap k L).codRestrict W.toSubring hc).toAlgebra
  let i : W →ₐ[k] L := ⟨W.subtype,fun _ => rfl⟩
  let π := (IsLocalRing.residue V).comp (restrictInclusion L V)
  have he (z : W) : Reduces V (algebraMap L E z.val) (π z) :=
    ⟨restrictInclusion L V z,rfl,rfl⟩
  let p : W →ₐ[k] Resid V := ⟨π,fun c => (he (algebraMap k W c)).unique
    (by change Reduces V (algebraMap L E (algebraMap k L c)) _
        rw [← IsScalarTower.algebraMap_apply];exact hk c)⟩
  have hi : ¬ Function.Injective p.rangeRestrict := by
    let z : W := ⟨t,hm hz⟩
    intro h
    have h0 : z = 0 := h (Subtype.ext (((he z).unique hz).trans (map_zero p).symm))
    exact hn (congrArg Subtype.val h0)
  have hb := trdeg_le_of_injective i (show Function.Injective i from Subtype.val_injective)
  have hd := Price.strict_drop p.rangeRestrict p.rangeRestrict_surjective hi (hb.trans_lt ht)
  have hl : Algebra.adjoin k (Set.range y) ≤ p.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨l,rfl⟩
    exact ⟨⟨x l,hm (hr l)⟩,(he _).unique (hr l)⟩
  exact (field_trdeg_le hl).trans_lt (hd.trans_le hb)

end Septic.Motions
