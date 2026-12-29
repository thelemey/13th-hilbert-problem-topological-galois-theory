import Septic.CompressionStage

/-! Записка 52. Полная группа на поле семи меток при согласованном действии на исходной и новой семёрках. -/
namespace Septic.Ninety
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] {x z : Label → Ω}

theorem seven_labels (α : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L)
    (hp : PermutesSeven α X) (hX : ∀ i, (X i).val = x i)
    (hi : Function.Injective x) (hz : Function.Injective z)
    (ha : PairedAction E x z) (hk : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (hd : labelField k z ≤ E ⊔ L.restrictScalars k) : SevenOver E (labelField k z) := by
  let T := stageField L E
  letI : IsGalois E T := stage_galois L hk
  letI : Normal E T := IsGalois.to_normal
  obtain ⟨π,hπ⟩ := stage_action α X hp hk hm
  let D := labelField k z
  have hl : D ≤ T.restrictScalars k := by rw [show T = stageField L E from rfl,stageField_eq]; exact hd
  have hD : StableInside T D := by
    intro σ v hv
    obtain ⟨g,rfl⟩ := π.surjective σ
    obtain ⟨ν,hν,hz'⟩ := ha g
    have he : ν.restrictNormal T = π g := by
      obtain ⟨a,ha⟩ := π.surjective (ν.restrictNormal T)
      have he : a = g := by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        have hh := ν.restrictNormal_commutes T (stageValue L E (X i))
        rw [← ha] at hh
        have hp' : π a (stageValue L E (X i)) = stageValue L E (X (a • i)) := hπ a i
        rw [hp'] at hh
        apply hi
        change x (a • i) = x (g • i)
        exact (hX _).symm.trans (hh.trans ((congrArg ν (hX i)).trans (hν i)))
      exact ha.symm.trans (congrArg π he)
    have hh : D ≤ D.comap (ν.restrictScalars k).toAlgHom := by
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i,rfl⟩
      change ν (z i) ∈ D
      rw [hz']
      exact subset_adjoin k _ (Set.mem_range_self _)
    have eq : (π g v).val = ν v := by rw [← he]; exact ν.restrictNormal_commutes T v
    rw [eq]
    exact hh hv
  have hn : z 0 ∉ E := by
    intro he
    obtain ⟨g,hg⟩ := moveLabel 0 1
    obtain ⟨σ,_,hs⟩ := ha g
    have hh := hs 0
    rw [hg] at hh
    exact (by decide : (0:Label) ≠ 1)
      (hz (((σ.commutes (⟨z 0,he⟩ : E))).symm.trans hh))
  exact (stable_degree π hl hD (subset_adjoin k _ (Set.mem_range_self 0)) hn).2

end Septic.Ninety
