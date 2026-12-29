import Septic.HasseGaussPair

/-! Записка 55. §6. Деление обоих аргументов на константу сохраняет поле пары. При нулевом вычете скаляра получаются нужные специализации b и c. -/
namespace Septic.HasseWitt
open IntermediateField IsLocalRing
open scoped IntermediateField
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {u v x : M} {p q t : Resid V}

theorem scale_pair (K : Type) [Field K] [Algebra K M] (u v : M) {d : K} (hd : d ≠ 0) :
    K⟮u / algebraMap K M d,v / algebraMap K M d⟯ = K⟮u,v⟯ := by
  let c := algebraMap K M d
  let E := K⟮u/c,v/c⟯
  have hc : c ≠ 0 := (map_ne_zero_iff _ (algebraMap K M).injective).mpr hd
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    have hu : u ∈ K⟮u,v⟯ := subset_adjoin _ _ (by simp)
    have hv : v ∈ K⟮u,v⟯ := subset_adjoin _ _ (by simp)
    exact Set.insert_subset (div_mem hu (K⟮u,v⟯.algebraMap_mem d))
      (Set.singleton_subset_iff.mpr (div_mem hv (K⟮u,v⟯.algebraMap_mem d)))
  have hu : u/c ∈ E := subset_adjoin _ _ (by simp)
  have hv : v/c ∈ E := subset_adjoin _ _ (by simp)
  have hm : c ∈ E := E.algebraMap_mem d
  have he := mul_mem hu hm
  have hf := mul_mem hv hm
  rw [div_mul_cancel₀ _ hc] at he hf
  exact adjoin_le_iff.mpr (Set.insert_subset he (Set.singleton_subset_iff.mpr hf))

theorem reduce_offset {d : K} (hd : d ≠ 0)
    (hd' : Reduces V (algebraMap K M d) 0) (hx : Reduces V x t)
    (hu : Reduces V ((u-x)/algebraMap K M d) p) : Reduces V u t := by
  have he := (hu.mul hd').add hx
  rwa [div_mul_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K M).injective).mpr hd),
    sub_add_cancel,mul_zero,zero_add] at he

end Septic.HasseWitt
