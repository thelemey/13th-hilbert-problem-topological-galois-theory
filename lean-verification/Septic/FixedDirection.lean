import Septic.BadDescent
import Septic.BaseChange

/-! Записка 42. Формулы (1) и (3) для композита, заданного вложениями.
Порождаемость и пересечение дают группу после замены базы.
Все три продолжения исходной производной строятся в доказательстве. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k F P]
    [IsScalarTower k M P] [IsScalarTower k E P]
    [IsScalarTower E M P] [IsScalarTower E F P] [CharZero E] [CharZero M] [CharZero F]
    [IsGalois E M] [FiniteDimensional E M] [FiniteDimensional E F]

theorem fixed_direction (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hi : MeetInBase E M F P) (hg : adjoin F (Set.range (algebraMap M P)) = ⊤)
    (δ : Derivation k E E) :
    ∃ (_ : IsGalois F P) (_ : FiniteDimensional F P)
      (d : Derivation k M M) (η : Derivation k F F) (D : Derivation k P P)
      (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η) (hv : ExtendsDerivation η D),
      ExtendsDerivation d D ∧ FiniteDimensional (constants δ) hf.field ∧
      ∀ (A : IntermediateField E M) (B : IntermediateField F P),
        finrank E A = 7 → finrank F B = 7 →
        directionIndex hv B = directionIndex hm A ∨
          (directionIndex hm A = 0 ∧ directionIndex hv B = 6 ∧
           2520 * finrank (constants δ) hf.field ∣ finrank E F ∧
           ∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P)) := by
  let j := IsScalarTower.toAlgHom E M P
  letI : IsGalois F P := composite_galois j hg
  obtain ⟨e,_⟩ := base_change_equiv j hg hi
  let τ := ρ.trans e.symm
  letI := Finite.of_equiv A7 τ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite F P
  letI := FiniteDimensional.trans E F P
  letI : IsAlgClosure E (AlgebraicClosure P) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans E P _⟩
  letI : IsGalois E (AlgebraicClosure P) := ⟨⟩
  obtain ⟨d,hm,_⟩ := unique_extension (M := M) δ
  obtain ⟨η,hf,_⟩ := unique_extension (M := F) δ
  obtain ⟨D,hv,_⟩ := unique_extension (M := P) η
  have hu := compatible_square hm hf hv
  refine ⟨inferInstance,inferInstance,d,η,D,hm,hf,hv,hu,hf.degree_dvd.1,?_⟩
  intro A B ha hb
  rcases index_change ρ τ hm hu hv hi ha hb with h | ⟨hz,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨hz,hs,jump_obstruction ρ τ hm hf hv hu ha hz hs⟩

end Septic
