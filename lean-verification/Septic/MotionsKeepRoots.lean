import Septic.MotionsStrictReduction

/-! Записка 61. §6. Сохранение базисных параметров даёт вложение всего исходного поля. На поле координат ранг строго падает. -/
namespace Septic.Motions
open IntermediateField Cardinal HasseWitt Places
open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {V : ValuationSubring E} [Algebra k (Resid V)]
    {ι : Type} {x : ι → L} {y : ι → Resid V}

theorem keep_roots [Finite ι] (hx : IsTranscendenceBasis k x)
    (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c))
    (hr : ∀ i, Reduces V (algebraMap L E (x i)) (y i)) (hy : AlgebraicIndependent k y) :
    ∃ j : L →ₐ[k] Resid V, ∀ z, Reduces V (algebraMap L E z) (j z) := by
  have hm (z : L) : algebraMap L E z ∈ V := by
    by_contra hn
    have hu : z ≠ 0 := by rintro rfl;rw [map_zero] at hn;exact hn V.zero_mem
    have hz : Reduces V (algebraMap L E z⁻¹) 0 :=
      Places.zero_iff.mpr (Or.inr (by rwa [map_inv₀,inv_inv]))
    have hh := strict_reduction hk hr (hx.cardinalMk_eq_trdeg.symm.trans_lt mk_lt_aleph0)
      (inv_ne_zero hu) hz
    rw [independent_trdeg hy,hx.cardinalMk_eq_trdeg] at hh
    exact (lt_irrefl _ hh)
  let i := (algebraMap L E).codRestrict V.toSubring hm
  let j := (IsLocalRing.residue V).comp i
  have hj (z : L) : Reduces V (algebraMap L E z) (j z) := ⟨i z,rfl,rfl⟩
  have he (c : k) : j (algebraMap k L c) = algebraMap k (Resid V) c := by
    have hh := hj (algebraMap k L c)
    rw [← IsScalarTower.algebraMap_apply] at hh
    exact hh.unique (hk c)
  exact ⟨⟨j,he⟩,hj⟩

theorem drop_coordinates [Fintype ι] {v : ι → E} {t : E}
    (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c))
    (hr : ∀ i, Reduces V (v i) (y i))
    (ht : t ∈ adjoin k (Set.range v)) (hn : t ≠ 0) (hz : Reduces V t 0) :
    rank k y < rank k v := by
  let D := adjoin k (Set.range v)
  let w (i : ι) : D := ⟨v i,subset_adjoin k _ (Set.mem_range_self i)⟩
  rw [← Nat.cast_lt (α:=Cardinal),cast_rank,cast_rank]
  exact strict_reduction (x:=w) (t:=(⟨t,ht⟩ : D)) hk hr
    ((trdeg_generators k v).trans_lt mk_lt_aleph0) (fun h => hn (congrArg Subtype.val h)) hz

end Septic.Motions
