import Septic.RestrictGalois

/-! Записка 42, лемма 1. Если на устойчивом подполе реализуется вся
группа Галуа, сохраняются степени всех промежуточных полей. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {C E M : Type} [Field C] [Field E] [Field M]
    [Algebra C M] [Algebra E M] [Algebra C E] [IsScalarTower C E M]

def intersection (D : IntermediateField C M) (A : IntermediateField E M) :
    IntermediateField C D := (A.restrictScalars C).comap D.val

theorem mem_intersection (D : IntermediateField C M) (A : IntermediateField E M)
    (z : D) : z ∈ intersection D A ↔ (z : M) ∈ A := Iff.rfl

theorem degree_fixed_field {L : Type} [Field L] [Algebra C L]
    [FiniteDimensional C L] [IsGalois C L] (H : Subgroup (L ≃ₐ[C] L)) :
    Module.finrank C (fixedField H) = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [H.index_mul_card, IsGalois.card_aut_eq_finrank,
    ← finrank_fixedField_eq_card, Module.finrank_mul_finrank]

variable [IsGalois E M] [FiniteDimensional E M]
    (D : IntermediateField C M) (A : IntermediateField E M)
    (τ : (M ≃ₐ[E] M) ≃* (D ≃ₐ[C] D))
    (hτ : ∀ σ (z : D), (τ σ z : M) = σ z)

include hτ in
theorem intersection_fixed :
    intersection D A = fixedField (A.fixingSubgroup.map τ.toMonoidHom) := by
  ext z
  rw [mem_intersection, mem_fixedField_iff]
  constructor
  · rintro hz _ ⟨σ,hσ,rfl⟩
    exact Subtype.ext ((hτ σ z).trans ((mem_fixingSubgroup_iff _ _).mp hσ z hz))
  · intro hz
    rw [← IsGalois.fixedField_fixingSubgroup A, mem_fixedField_iff]
    intro σ hσ
    rw [← hτ σ z, hz (τ σ) ⟨σ,hσ,rfl⟩]

include hτ in
theorem degree_intersection [IsGalois C D] [FiniteDimensional C D] :
    Module.finrank C (intersection D A) = Module.finrank E A := by
  rw [intersection_fixed D A τ hτ, degree_fixed_field]
  refine (A.fixingSubgroup.index_map_equiv τ).trans ?_
  rw [← degree_fixed_field, IsGalois.fixedField_fixingSubgroup]

variable {k : Type} [Field k] [Algebra k M] [Algebra k E]
    {δ : Derivation k E E} {d : Derivation k M M}

def ExtendsDerivation.field (hd : ExtendsDerivation δ d) :
    IntermediateField (constants δ) M where
  __ := (constants d).toSubfield
  algebraMap_mem' := fun a => by
    change d (algebraMap (constants δ) M a) = 0
    rw [IsScalarTower.algebraMap_apply (constants δ) E M,hd _,
      show δ (algebraMap (constants δ) E a) = 0 from a.property, map_zero]

omit [IsGalois E M] [FiniteDimensional E M] in
theorem ExtendsDerivation.mem_field (hd : ExtendsDerivation δ d) (x : M) :
    x ∈ hd.field ↔ d x = 0 := Iff.rfl

variable (ρ : A7 ≃* (M ≃ₐ[E] M)) (hd : ExtendsDerivation δ d)

omit [IsGalois E M] [FiniteDimensional E M] in
theorem ExtendsDerivation.no_new (hn : ¬NewConstant E d) :
    hd.field = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have he : z ∈ (⊥ : IntermediateField E M) := by
    by_contra he
    exact hn ⟨z,he,hz⟩
  obtain ⟨a,rfl⟩ := mem_bot.mp he
  have ha : δ a = 0 := (algebraMap E M).injective ((hd a).symm.trans
    ((show d (algebraMap E M a) = 0 from hz).trans (map_zero _).symm))
  exact mem_bot.mpr ⟨⟨a,ha⟩,rfl⟩

omit [FiniteDimensional E M] in
include ρ in
theorem constants_galois : FiniteDimensional (constants δ) hd.field ∧
    IsGalois (constants δ) hd.field ∧
    Function.Surjective (restricted ρ.toMonoidHom hd.field
      (fun g => constants_stable hd (ρ g))) := by
  apply restricted_galois
  intro a ha
  have hz : δ a = 0 := (algebraMap E M).injective ((hd a).symm.trans
    ((show d (algebraMap E M a) = 0 from ha).trans (map_zero _).symm))
  exact ⟨⟨a,hz⟩,rfl⟩

omit [FiniteDimensional E M] in
include ρ in
theorem constants_full (hn : NewConstant E d) :
    adjoin E (hd.field : Set M) = ⊤ ∧ Module.finrank (constants δ) hd.field = 2520 ∧
      ∃ τ : (M ≃ₐ[E] M) ≃* (hd.field ≃ₐ[constants δ] hd.field),
        ∀ σ (z : hd.field), (τ σ z : M) = σ z := by
  obtain ⟨z,hne,hz⟩ := hn
  obtain ⟨hf,hg,hs⟩ := constants_galois ρ hd
  obtain ⟨hi,ht⟩ := restricted_faithful ρ hd.field (fun g => constants_stable hd (ρ g))
    (show z ∈ hd.field from hz) hne
  let e := MulEquiv.ofBijective _ ⟨hi,hs⟩
  refine ⟨ht,?_,ρ.symm.trans e,?_⟩
  · rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr e.toEquiv, order_A7]
  · intro σ a
    change ρ (ρ.symm σ) a = σ a
    rw [ρ.apply_symm_apply]

end Septic
