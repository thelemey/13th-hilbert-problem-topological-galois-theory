import Septic.HasseDescendConclusion
import Septic.DiagonalField

/-! Записка 55. §7. Неподвижное поле чётных перестановок в большей реализации и подъём квадратного корня дискриминанта. -/
namespace Septic.HasseWitt
open IntermediateField Equiv
open scoped IntermediateField
variable {B M : Type} [Field B] [Field M] [Algebra B M] {y : Label → M}
    (σ : Perm Label ≃* (M ≃ₐ[B] M)) (hσ : ∀ g i, σ g (y i) = y (g i))

def alternatingAction : A7 →* (M ≃ₐ[B] M) :=
  σ.toMonoidHom.comp (alternatingGroup Label).subtype

noncomputable abbrev evenField := fixedField (alternatingAction σ).range

theorem even_isGalois [FiniteDimensional B M] : IsGalois (evenField σ) M :=
  galois_fixed _

theorem even_isomorphism [FiniteDimensional B M] :
    ∃ π : A7 ≃* (M ≃ₐ[evenField σ] M), ∀ g u, π g u = σ g.val u := by
  have hi : Function.Injective (alternatingAction σ) :=
    fun _ _ he => Subtype.ext (σ.injective he)
  exact ⟨(MonoidHom.ofInjective hi).trans (subgroupEquivAlgEquiv _),fun _ _ => rfl⟩

include hσ in
theorem delta_fixed : delta y ∈ evenField σ := by
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨g,rfl⟩
  exact (map_delta_perm (σ g.val) g.val (hσ g.val)).trans (delta_even y g.property)

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a b c : Ω} {x : Label → Ω}
    {U D : IntermediateField k Ω} (τ : Perm Label ≃* (labelField U x ≃ₐ[U] labelField U x))
    (hτ : ∀ g i, τ g (labelIn U x i) = labelIn U x (g i))

include hτ in
theorem lift_oriented (hc : coeffField k a b c ≤ U) (hd : D ≤ U) :
    ∀ w ∈ orientedBase k a b c x ⊔ D, ∃ d : evenField τ,
      (labelField U x).val.toRingHom (algebraMap (evenField τ) (labelField U x) d) = w := by
  let L := labelField U x
  let R := ((evenField τ).map L.val).restrictScalars k
  have hu : U ≤ R := by
    intro w hw
    exact ⟨_,(evenField τ).algebraMap_mem (⟨w,hw⟩ : U),rfl⟩
  have ho : orientedBase k a b c x ≤ R := by
    apply adjoin_le_iff.mpr
    apply Set.insert_subset
    · have hp := delta_fixed τ hτ
      rw [← delta_label U x]
      exact ⟨_,hp,rfl⟩
    exact (subset_adjoin k _).trans (hc.trans hu)
  intro w hw
  obtain ⟨v,hv,he⟩ := (sup_le ho (hd.trans hu)) hw
  exact ⟨⟨v,hv⟩,he⟩

end Septic.HasseWitt
