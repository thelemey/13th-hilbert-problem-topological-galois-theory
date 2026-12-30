import Septic.PriceIndex

/-! Записка 58. §2. Получение компоненты с точным действием из любого однопараметрического спуска. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}

theorem model_curve [IsAlgClosed k] [CharZero k] [FiniteDimensional E (joinField j E)]
    [Nontrivial (GroupAt j E)] (hu : Function.Injective ρ) (he : base ρ j ≤ E)
    (hd : FullDescent ρ j he 1) :
    ∃ U : IntermediateField k (joinField j E), Component E U := by
  let C := fixedField ρ.range
  let L := joinField j E
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C L := ((algebraMap E L).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional C P := (action_size hu).1
  let J : P →ₐ[C] L := ⟨(intoJoin j E).toRingHom,fun _ => rfl⟩
  apply projected (C:=C) (E:=E) hd J
  apply IntermediateField.map_injective L.val
  rw [adjoin_map,← Set.range_comp]
  change L = (⊤ : IntermediateField E L).map L.val
  ext z
  constructor
  · exact fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩
  · rintro ⟨y,_,rfl⟩
    exact y.property

theorem reduction [IsAlgClosed k] [CharZero k] (hu : Function.Injective ρ)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E) (hd : FullDescent ρ j he 1) :
    IsGalois E (joinField j E) ∧ FiniteDimensional E (joinField j E) ∧ 0 < sheets j E ∧
    ∃ f : GroupAt j E →* G, Function.Injective f ∧ Compatible ρ f ∧
      PriceFormula ρ j E f.range ∧
      ((f.range = ⊥ ∧ Nat.card G ≤ extensionDegree (base ρ j) E) ∨
        ∃ U : IntermediateField k (joinField j E), Component E U) := by
  obtain ⟨hg,hm,f,hi,hf⟩ := restriction hu he
  have hh := index_formula hu hg hi hf
  rw [hh.degree] at hp
  have hs := Nat.pos_of_mul_pos_left hp
  refine ⟨hg,hm,hs,f,hi,hf,hh,?_⟩
  rcases subsingleton_or_nontrivial (GroupAt j E) with h|h
  · have hb : f.range = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨σ,rfl⟩
      rw [Subsingleton.elim σ 1,map_one]
      exact Subgroup.one_mem _
    left
    refine ⟨hb,?_⟩
    rw [hh.degree,hb,Subgroup.index_bot]
    exact Nat.le_mul_of_pos_right _ hs
  exact Or.inr (model_curve hu he hd)

end Septic.Price
