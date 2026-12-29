import Septic.HasseCover
import Septic.HasseResidueRoots

/-! Записка 55. §7. Степень 5040 для поля вычетов, порождённого метками внутри произвольного надполя. -/
namespace Septic.HasseWitt
open IntermediateField Module Polynomial
open scoped IntermediateField
variable {k R : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    [Field R] [Algebra k R] {t : R} {z : Label → R} (ht : Transcendental k t)

include ht

theorem family_separable : (septic t t (t^6)).Separable := by
  letI := charP_of_injective_algebraMap' k k⟮t⟯ 17
  have hs := separable (trans_parameter ht) (top_parameter k t)
  have he := (separable_map (algebraMap k⟮t⟯ R)).mpr hs
  simpa [family,septic,parameter] using he

theorem labeled_degree (hz : RootLabels t t (t^6) z) :
    finrank k⟮t⟯ (labelField k⟮t⟯ z) = 5040 := by
  let A := k⟮t⟯
  let L := labelField A z
  let s := algebraMap A L (parameter k t)
  let y := labelIn A z
  let j := IsScalarTower.toAlgHom k A L
  have hs : Transcendental k s := fun ha => ht (ha.algHom (L.val.restrictScalars k))
  have hr : RootLabels (algebraMap A R (parameter k t)) (algebraMap A R (parameter k t))
      (algebraMap A R ((parameter k t)^6)) z := by rw [map_pow];exact hz
  have hy : RootLabels s s (s^6) y := by
    have hh := hr.lift_K
    rw [map_pow] at hh
    exact hh
  have hu : j.fieldRange = k⟮s⟯ := by
    rw [AlgHom.fieldRange_eq_map,← top_parameter k t,adjoin_map,Set.image_singleton]
    rfl
  have hg : adjoin k⟮s⟯ (Set.range y) = ⊤ := by
    let B := adjoin k⟮s⟯ (Set.range y)
    refine eq_top_iff.mpr fun w _ => ?_
    have hw : w ∈ adjoin A (Set.range y) := by rw [labelIn_generate];trivial
    refine adjoin_induction A (p:=fun x _ => x ∈ B) ?_ ?_ ?_ ?_ ?_ hw
    · exact fun _ h => subset_adjoin _ _ h
    · intro a
      have ha : j a ∈ k⟮s⟯ := hu ▸ (show j a ∈ j.fieldRange from ⟨a,rfl⟩)
      exact B.algebraMap_mem (⟨j a,ha⟩ : k⟮s⟯)
    · exact fun _ _ _ _ => B.add_mem
    · exact fun _ _ => B.inv_mem
    · exact fun _ _ _ _ => B.mul_mem
  have hm : Cover k s y := ⟨hs,hy,hg⟩
  have hd := hm.properties.2.2.1
  unfold s at hd
  rw [parameter_degree_mul,top_parameter,IntermediateField.finrank_top,one_mul] at hd
  exact hd

end Septic.HasseWitt
