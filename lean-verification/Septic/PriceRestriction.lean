import Septic.PriceComponent
import Septic.CostFixedDegree
import Septic.Composite

/-! Записка 58. §2. Ограничение на поле представления и неподвижное поле стабилизатора компоненты. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}

abbrev joinField (j : P →ₐ[k] Ω) (E : IntermediateField k Ω) :=
  adjoin E (Set.range j)

def intoJoin (j : P →ₐ[k] Ω) (E : IntermediateField k Ω) :
    P →ₐ[k] joinField j E :=
  j.codRestrict ((joinField j E).restrictScalars k).toSubalgebra fun a =>
    subset_adjoin E (Set.range j) (Set.mem_range_self a)

abbrev GroupAt (j : P →ₐ[k] Ω) (E : IntermediateField k Ω) :=
  joinField j E ≃ₐ[E] joinField j E

omit [Finite G] in
def Compatible (ρ : G →* (P ≃ₐ[k] P)) (f : GroupAt j E →* G) : Prop :=
  ∀ σ a, intoJoin j E (ρ (f σ) a) = σ (intoJoin j E a)

omit [Finite G] in
theorem compatible_intersection {f : GroupAt j E →* G} (h : Compatible ρ f)
    [FiniteDimensional E (joinField j E)] (hg : IsGalois E (joinField j E)) :
    E ⊓ j.fieldRange = (fixedField (f.range.map ρ)).map j := by
  ext x
  constructor
  · rintro ⟨hx,a,rfl⟩
    refine ⟨a,(mem_fixedField_iff _ _).mpr ?_,rfl⟩
    rintro _ ⟨_,⟨σ,rfl⟩,rfl⟩
    apply (intoJoin j E).injective
    exact (h σ a).trans (σ.commutes (⟨j a,hx⟩ : E))
  rintro ⟨a,ha,rfl⟩
  refine ⟨?_,a,rfl⟩
  have hh (σ : GroupAt j E) : σ (intoJoin j E a) = intoJoin j E a := by
    rw [← h σ,(mem_fixedField_iff _ _).mp ha _ ⟨_,⟨σ,rfl⟩,rfl⟩]
  obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hh
  exact (show (b : Ω) = j a from congrArg Subtype.val hb) ▸ b.property

theorem restriction (hu : Function.Injective ρ) (he : base ρ j ≤ E) :
    IsGalois E (joinField j E) ∧ FiniteDimensional E (joinField j E) ∧
    ∃ f : GroupAt j E →* G, Function.Injective f ∧ Compatible ρ f := by
  let C := fixedField ρ.range
  let L := joinField j E
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C L := ((algebraMap E L).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let J : P →ₐ[C] L := ⟨(intoJoin j E).toRingHom,fun _ => rfl⟩
  have ht : adjoin E (Set.range J) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [adjoin_map,← Set.range_comp]
    change L = (⊤ : IntermediateField E L).map L.val
    ext z
    constructor
    · exact fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩
    · rintro ⟨y,_,rfl⟩
      exact y.property
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : IsGalois C P := IsGalois.of_fixed_field P ρ.range
  let π : G ≃* (P ≃ₐ[C] P) :=
    (MonoidHom.ofInjective hu).trans (FixedPoints.toAlgAutMulEquiv ρ.range P)
  obtain ⟨r,hi,hr⟩ := composite_restriction J ht
  let f := π.symm.toMonoidHom.comp r
  have hf : Function.Injective f := π.symm.injective.comp hi
  letI : IsGalois E L := composite_galois J ht
  letI : Finite (L ≃ₐ[E] L) := Finite.of_injective f hf
  refine ⟨inferInstance,IsGalois.finiteDimensional_of_finite E L,f,hf,fun σ a => ?_⟩
  change J (π (π.symm (r σ)) a) = σ (J a)
  rw [π.apply_symm_apply,hr]

end Septic.Price
