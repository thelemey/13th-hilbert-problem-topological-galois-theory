import Septic.IndexChange

/-! Записка 42, следствие 3. Случай нормального расширения базы. -/
namespace Septic
open Module IntermediateField

variable {E M F P Ω : Type} [Field E] [Field M] [Field F] [Field P] [Field Ω]
    [Algebra E F] [Normal E F]

theorem normal_closure_image [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω] :
    normalClosure E F Ω ≤ (IsScalarTower.toAlgHom E F Ω).fieldRange := by
  apply normalClosure_le_iff.mpr
  rintro φ _ ⟨x,rfl⟩
  exact ⟨φ.restrictNormal F x,φ.restrictNormal_commutes F x⟩

variable [Algebra E M] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E F P] [IsScalarTower E M P] [IsGalois E M] [FiniteDimensional E M]

omit [IsScalarTower E M P] in
theorem normal_not_contains (ρ : A7 ≃* (M ≃ₐ[E] M)) (hi : MeetInBase E M F P) :
    ¬∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P) := by
  intro h
  let Ω := AlgebraicClosure P
  have he : (⊤ : IntermediateField E M) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x _
    obtain ⟨y,hy⟩ := normal_closure_image (h x)
    refine mem_bot.mpr (hi x ⟨y,(algebraMap P Ω).injective ?_⟩)
    exact hy
  have hh := IntermediateField.finrank_top' (F := E) (E := M)
  rw [he,IntermediateField.finrank_bot,degree_A7 ρ] at hh
  contradiction

variable {k : Type} [Field k] [CharZero E] [CharZero F] [Algebra k E] [Algebra k M]
    [Algebra k F] [Algebra k P] [IsGalois F P] [FiniteDimensional E F] [FiniteDimensional F P]
    {δ : Derivation k E E} {d : Derivation k M M} {η : Derivation k F F} {D : Derivation k P P}

theorem index_eq_normal (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η)
    (hu : ExtendsDerivation d D) (hv : ExtendsDerivation η D)
    {A : IntermediateField E M} {B : IntermediateField F P} (hi : MeetInBase E M F P)
    (ha : finrank E A = 7) (hb : finrank F B = 7) :
    directionIndex hv B = directionIndex hm A := by
  letI := FiniteDimensional.trans E F P
  letI : IsAlgClosure E (AlgebraicClosure P) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans E P _⟩
  letI : IsGalois E (AlgebraicClosure P) := ⟨⟩
  exact index_eq_of_normal_closure ρ τ hm hf hu hv hi ha hb (normal_not_contains ρ hi)

end Septic
