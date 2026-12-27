import Septic.LineRestriction

/-! Записка 42, §5. Минимальное поле определения прямой.
Отношения берём по всем элементам E, что устраняет выбор координат. -/
namespace Septic
open IntermediateField

variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k F] [Algebra E F]
    {η : Derivation k F F}

noncomputable def lineField (E : Type) [Field E] [Algebra E F] (η : Derivation k F F) :
    IntermediateField E F :=
  adjoin E (Set.range fun p : E × E =>
    η (algebraMap E F p.1) / η (algebraMap E F p.2))

theorem lineField_le (J : IntermediateField E F) :
    lineField E η ≤ J ↔
      ∀ a b : E, η (algebraMap E F a) / η (algebraMap E F b) ∈ J := by
  rw [lineField,adjoin_le_iff]
  exact ⟨fun h a b => h ⟨(a,b),rfl⟩,by rintro h _ ⟨⟨a,b⟩,rfl⟩; exact h a b⟩

theorem lineField_scale (E : Type) [Field E] [Algebra E F] {c : F} (hc : c ≠ 0) :
    lineField E (c • η) = lineField E η := by
  unfold lineField
  simp only [Derivation.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

theorem normalized_field {b : E} (hb : η (algebraMap E F b) ≠ 0) :
    lineField E η = adjoin E (Set.range fun x : E =>
      η (algebraMap E F x) / η (algebraMap E F b)) := by
  let J := adjoin E (Set.range fun x : E => η (algebraMap E F x) / η (algebraMap E F b))
  have hj (a : E) : η (algebraMap E F a) / η (algebraMap E F b) ∈ J :=
    subset_adjoin E _ ⟨a,rfl⟩
  apply le_antisymm
  · rw [lineField_le]
    intro x y
    simpa only [div_div_div_cancel_right₀ hb] using J.div_mem (hj x) (hj y)
  · apply adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact (lineField_le _).mp le_rfl x b

variable [Algebra k E] [IsScalarTower k E F] [CharZero E] [FiniteDimensional E F]

theorem lineField_minimal (hne : η ≠ 0) (J : IntermediateField E F) :
    lineField E η ≤ J ↔
      ∃ (δ : Derivation k J J) (c : F), c ≠ 0 ∧ ExtendsDerivation δ (c • η) := by
  letI : IsScalarTower k J F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero J := charZero_of_injective_algebraMap (algebraMap E J).injective
  constructor
  · intro hj
    obtain ⟨b,hb⟩ := direction_nonzero (E := E) hne
    let c := (η (algebraMap E F b))⁻¹
    have hs (a : E) : (c • η) (algebraMap E F a) ∈ Set.range (algebraMap J F) := by
      refine ⟨⟨_,(lineField_le J).mp hj a b⟩,?_⟩
      rw [Derivation.smul_apply,smul_eq_mul,mul_comm]
      exact div_eq_mul_inv _ _
    obtain ⟨δ,hd⟩ := restrict_from_base hs
    exact ⟨δ,c,inv_ne_zero hb,hd⟩
  · rintro ⟨δ,c,hc,h⟩
    rw [← lineField_scale (η := η) E hc,lineField_le]
    intro x y
    rw [IsScalarTower.algebraMap_apply E J F,IsScalarTower.algebraMap_apply E J F y,h _,h _]
    exact J.div_mem (δ (algebraMap E J x)).property (δ (algebraMap E J y)).property

end Septic
