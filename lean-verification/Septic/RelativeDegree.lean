import Septic.Directions

/-! Записка 39, §3. Степень относительного алгебраического замыкания
на каждом промежуточном поле расширения с группой A₇. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

variable {C E M : Type} [Field C] [Field E] [Field M]
    [Algebra C M] [Algebra E M] [Algebra C E] [IsScalarTower C E M]
variable (C) (A : IntermediateField E M)

def relativeIntersection :
    intersection (algebraicClosure C M) A ≃ₐ[C] algebraicClosure C A where
  toFun x := ⟨⟨x.val.val,x.property⟩,
    (map_mem_algebraicClosure_iff (A.val.restrictScalars C)).mp x.val.property⟩
  invFun x := ⟨⟨x.val.val,(map_mem_algebraicClosure_iff
    (A.val.restrictScalars C)).mpr x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {C}
def NewAlgebraic (C E M : Type) [Field C] [Field E] [Field M] [Algebra C M]
    [Algebra E M] : Prop := ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ IsAlgebraic C z

variable (hc : algebraicClosure C E = ⊥)

include hc in
theorem relative_trivial (hn : ¬NewAlgebraic C E M) : algebraicClosure C M = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have he : z ∈ (⊥ : IntermediateField E M) := by
    by_contra he
    exact hn ⟨z,he,mem_algebraicClosure_iff.mp hz⟩
  obtain ⟨a,rfl⟩ := mem_bot.mp he
  have ha := (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom C E M)).mp hz
  rw [hc] at ha
  obtain ⟨c,rfl⟩ := mem_bot.mp ha
  exact mem_bot.mpr ⟨c,IsScalarTower.algebraMap_apply C E M c⟩

variable [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))

include ρ hc in
theorem relative_full (hn : NewAlgebraic C E M) :
    let D := algebraicClosure C M
    FiniteDimensional C D ∧ IsGalois C D ∧ adjoin E (D : Set M) = ⊤ ∧
      ∃ τ : (M ≃ₐ[E] M) ≃* (D ≃ₐ[C] D), ∀ σ (z : D), (τ σ z : M) = σ z := by
  let D := algebraicClosure C M
  have hs (g : A7) (a : M) (ha : a ∈ D) : ρ g a ∈ D :=
    (map_mem_algebraicClosure_iff ((ρ g).restrictScalars C).toAlgHom).mpr ha
  have hi (a : E) (ha : algebraMap E M a ∈ D) : ∃ c : C, algebraMap C E c = a := by
    have hh := (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom C E M)).mp ha
    rw [hc] at hh
    exact mem_bot.mp hh
  obtain ⟨hf,hg,hsur⟩ := restricted_galois ρ D hs hi
  obtain ⟨z,hne,hz⟩ := hn
  obtain ⟨hinj,ht⟩ := restricted_faithful ρ D hs (mem_algebraicClosure_iff.mpr hz) hne
  let e := MulEquiv.ofBijective _ ⟨hinj,hsur⟩
  refine ⟨hf,hg,ht,ρ.symm.trans e,?_⟩
  intro σ a
  change ρ (ρ.symm σ) a = σ a
  rw [ρ.apply_symm_apply]

include ρ hc in
theorem relative_degree (hn : NewAlgebraic C E M) :
    finrank C (algebraicClosure C A) = finrank E A := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨hf,hg,_,τ,hτ⟩ := relative_full hc ρ hn
  exact (relativeIntersection C A).toLinearEquiv.finrank_eq.symm.trans
    (degree_intersection _ A τ hτ)

include ρ hc in
theorem seven_or_one (ha : finrank E A = 7) :
    (¬NewAlgebraic C E M ∧ algebraicClosure C A = ⊥) ∨
    (NewAlgebraic C E M ∧ finrank C (algebraicClosure C A) = 7) := by
  by_cases hn : NewAlgebraic C E M
  · exact Or.inr ⟨hn,(relative_degree A hc ρ hn).trans ha⟩
  · refine Or.inl ⟨hn,IntermediateField.finrank_eq_one_iff.mp ?_⟩
    rw [← (relativeIntersection C A).toLinearEquiv.finrank_eq]
    have he := relative_trivial hc hn
    rw [he]
    exact (degree_intersection_bot (⊥ : IntermediateField C M) A rfl)

end Septic
