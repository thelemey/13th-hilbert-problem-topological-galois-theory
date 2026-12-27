import Septic.ProductAction

/-! Записка 42, формула (2). Группа Галуа поля MD над EK.
Степени и формула действия проверены для произвольных конечных
расширений Галуа M/E и D/K указанного вида. -/
namespace Septic
open Module IntermediateField
open scoped TensorProduct

variable {E T : Type} [Field E] [Field T] [Algebra E T]

theorem fixed_by_degree [FiniteDimensional E T] {G : Type} [Group G]
    (B : IntermediateField E T) (γ : G →* (T ≃ₐ[E] T)) (hi : Function.Injective γ)
    (hl : B ≤ fixedField γ.range) (he : finrank E T = finrank E B * Nat.card G) :
    B = fixedField γ.range := by
  have hh : finrank (fixedField γ.range) T = Nat.card G := by
    rw [finrank_fixedField_eq_card]
    exact Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv
  apply IntermediateField.eq_of_le_of_finrank_eq hl
  apply Nat.mul_right_cancel (show 0 < finrank (fixedField γ.range) T from finrank_pos)
  rw [finrank_mul_finrank,hh,he]

theorem full_action [FiniteDimensional E T] {G : Type} [Group G]
    (B : IntermediateField E T) (γ : G →* (T ≃ₐ[E] T)) (hi : Function.Injective γ)
    (hb : B = fixedField γ.range) :
    IsGalois B T ∧ finrank B T = Nat.card G ∧
      ∃ π : G ≃* (T ≃ₐ[B] T), ∀ g z, π g z = γ g z := by
  subst B
  exact ⟨galois_fixed _,(finrank_fixedField_eq_card _).trans
    (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv),
    (MonoidHom.ofInjective hi).trans (subgroupEquivAlgEquiv γ.range),fun _ _ => rfl⟩

variable {C K M D : Type} [Field C] [Field K] [Field M] [Field D]
    [Algebra C M] [Algebra C D] [Algebra M T] [Algebra C T] [IsScalarTower C M T]
    [Algebra C E] [Algebra E M] [IsScalarTower C E M] [IsScalarTower E M T]
    [Algebra C K] [Algebra K D] [IsScalarTower C K D] [IsScalarTower C E T]
    [CharZero C] [FiniteDimensional C K] [FiniteDimensional K D] [IsGalois K D]
    [FiniteDimensional E M] [IsGalois E M]

theorem product_group (K : Type) [Field K] [Algebra C K] [Algebra K D] [IsScalarTower C K D]
    [FiniteDimensional C K] [FiniteDimensional K D] [IsGalois K D]
    (hc : algebraicClosure C E = ⊥) (e : M ⊗[C] D ≃ₐ[M] T) :
    let B := adjoin E (Set.range (rightBase K e))
    IsGalois B T ∧ finrank B T = finrank E M * finrank K D ∧
      ∃ π : ((M ≃ₐ[E] M) × (D ≃ₐ[K] D)) ≃* (T ≃ₐ[B] T),
        ∀ g a b, π g (e (a ⊗ₜ[C] b)) = e (g.1 a ⊗ₜ[C] g.2 b) := by
  intro B
  letI := FiniteDimensional.trans C K D
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [tensor_degree e]; exact finrank_pos)
  letI := FiniteDimensional.trans E M T
  obtain ⟨γ,hi,hγ⟩ := product_action (E := E) K e
  have hl : B ≤ fixedField γ.range := by
    apply adjoin_le_iff.mpr
    rintro z ⟨x,rfl⟩
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨g,rfl⟩
    change γ g (e ((1 : M) ⊗ₜ[C] algebraMap K D x)) = _
    rw [hγ,map_one,g.2.commutes]
    rfl
  have ho : Nat.card ((M ≃ₐ[E] M) × (D ≃ₐ[K] D)) = finrank E M * finrank K D := by
    rw [Nat.card_prod,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank]
  have hb : B = fixedField γ.range := by
    apply fixed_by_degree B γ hi hl
    rw [ho,← finrank_mul_finrank E M T,tensor_degree e,← finrank_mul_finrank C K D,
      show finrank E B = finrank C K from rightBase_degree hc e,mul_left_comm]
  obtain ⟨hg,hd,π,hπ⟩ := full_action B γ hi hb
  exact ⟨hg,hd.trans ho,π,fun g a b => (hπ g _).trans (hγ g a b)⟩

end Septic
