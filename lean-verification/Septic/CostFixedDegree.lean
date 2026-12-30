import Septic.CostTheoremTwo
import Septic.CostMaximum

/-! Записка 60. §3. Поле первых сомножителей имеет степень, равную их индексу. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ} [∀ i, NeZero (m i)]
    {E : IntermediateField k P}

theorem fixed_size {H : Subgroup (P ≃ₐ[k] P)} [Finite H] :
    FiniteDimensional (fixedField H) P ∧ finrank (fixedField H) P = Nat.card H := by
  letI := Fintype.ofFinite H
  exact ⟨inferInstanceAs (FiniteDimensional (FixedPoints.subfield H P) P),
    (FixedPoints.finrank_eq_card H P).trans Nat.card_eq_fintype_card.symm⟩

theorem action_size (hu : Function.Injective τ) :
    FiniteDimensional (fixedField τ.range) P ∧ finrank (fixedField τ.range) P = Nat.card A := by
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  obtain ⟨h,he⟩ := fixed_size (H:=τ.range)
  exact ⟨h,he.trans (Nat.card_congr (MonoidHom.ofInjective hu).symm.toEquiv)⟩

omit [Finite A] in
theorem field_le (τ : A →* (P ≃ₐ[k] P)) (B : Subgroup A) :
    fixedField τ.range ≤ fixedField (B.map τ) := by
  intro b hb
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨a,_,rfl⟩
  exact (mem_fixedField_iff _ _).mp hb _ ⟨a,rfl⟩

theorem subgroup_degree (hu : Function.Injective τ) (B : Subgroup A) :
    extensionDegree (fixedField τ.range) (fixedField (B.map τ)) = B.index := by
  let C := fixedField τ.range
  let D := fixedField (B.map τ)
  let h := field_le τ B
  letI : Finite (B.map τ) :=
    Finite.of_surjective (τ.subgroupMap B) (τ.subgroupMap_surjective B)
  obtain ⟨_,hc⟩ := action_size hu
  obtain ⟨_,hd⟩ := fixed_size (H:=B.map τ)
  rw [Subgroup.card_map_of_injective hu] at hd
  letI : Algebra C D := (inclusion h).toAlgebra
  letI : IsScalarTower C D P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [degree_eq h]
  change finrank C D = B.index
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=B))
  rw [B.index_mul_card,← hd,finrank_mul_finrank C D P,hc]

def orbitValues (τ : A →* (P ≃ₐ[k] P)) : P →ₐ[fixedField τ.range] (A → P) where
  toFun x a := τ a x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  commutes' x := funext fun a => (mem_fixedField_iff _ _).mp x.property (τ a) ⟨a,rfl⟩

end Septic.Cost
