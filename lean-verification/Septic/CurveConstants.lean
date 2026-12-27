import Septic.DerivativeEvaluation

/-! Записка 42, §7. На поле кривой достаточно убить один
непостоянный элемент. Действие на кривой обнаруживается на константах. -/
namespace Septic
open IntermediateField

variable {k P F : Type} [Field k] [Field P] [Field F] [Algebra k P]
    [CharZero k] [IsAlgClosed k]

theorem curve_killed (D : IntermediateField k P) (ht : Algebra.trdeg k D = 1)
    {u : P} (hu : u ∈ D) (hne : u ∉ (⊥ : IntermediateField k P))
    (d : Derivation k P P) (hd : d u = 0) : ∀ z ∈ D, d z = 0 := by
  let a : D := ⟨u,hu⟩
  have ha : Transcendental k a := by
    intro he
    have hh : u ∈ algebraicClosure k P := mem_algebraicClosure_iff.mpr (he.algHom D.val)
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k P)] at hh
    exact hne hh
  have hb : IsTranscendenceBasis k ![a] :=
    (algebraicIndependent_iff_transcendental.mpr ha).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [ht])
  let L := adjoin k (Set.range ![a])
  letI : Algebra.IsAlgebraic L D := hb.isAlgebraic_field
  have hs : ∀ x ∈ L, d (D.val x) = 0 := by
    intro x hx
    refine adjoin_induction k (p := fun y _ => d (D.val y) = 0) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      exact hd
    · intro a
      rw [D.val.commutes,d.map_algebraMap]
    · intro b c _ _ h₁ h₂
      rw [map_add,map_add,h₁,h₂,add_zero]
    · intro b _ h
      rw [map_inv₀,d.leibniz_inv,h,smul_zero]
    · intro b c _ _ h₁ h₂
      rw [map_mul,d.leibniz,h₁,h₂,smul_zero,smul_zero,add_zero]
  intro z hz
  have he := (Algebra.IsAlgebraic.isAlgebraic (R := L) (⟨z,hz⟩ : D)).algHom
    (IsScalarTower.toAlgHom L D P)
  exact kills_algebraic d (fun x : L => hs x x.property) he

variable [Algebra F P]

omit [CharZero k] [IsAlgClosed k] in
theorem faithful_outside (τ : A7 ≃* (P ≃ₐ[F] P)) (D : IntermediateField k P)
    (hf : ∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1) :
    ∃ z ∈ D, z ∉ (⊥ : IntermediateField F P) := by
  by_contra! h
  obtain ⟨g,hg⟩ := exists_ne (1 : A7)
  apply hg
  apply hf
  intro z hz
  obtain ⟨x,rfl⟩ := mem_bot.mp (h z hz)
  exact (τ g).commutes x

theorem curve_new_constant (τ : A7 ≃* (P ≃ₐ[F] P)) (D : IntermediateField k P)
    (ht : Algebra.trdeg k D = 1) (hf : ∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1)
    {u : P} (hu : u ∈ D) (hne : u ∉ (⊥ : IntermediateField k P))
    (d : Derivation k P P) (hd : d u = 0) : NewConstant F d := by
  obtain ⟨z,hz,ho⟩ := faithful_outside τ D hf
  exact ⟨z,ho,curve_killed D ht hu hne d hd z hz⟩

end Septic
