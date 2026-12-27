import Septic.LineIndex
import Septic.SmallComposite

/-! Записка 42, §5. Минимальное поле прямой индекса шесть
одновременно минимально для спуска с сохранением индекса. -/
namespace Septic
open IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower k E F] [IsScalarTower k F P] [IsScalarTower E F P] [IsScalarTower E M P]
    [CharZero E] [CharZero F] [IsGalois E M] [IsGalois F P]
    [FiniteDimensional E M] [FiniteDimensional E F] [FiniteDimensional F P]
    (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hi : MeetInBase E M F P) (hg : adjoin F (Set.range (algebraMap M P)) = ⊤)
    (hn : ¬∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P))
    {η : Derivation k F F} {B : IntermediateField F P} (hs : BadAt η B)

include ρ hi hg hn hs

theorem minimal_line_iff (J : IntermediateField E F) :
    LineDescended J (adjoin J (Set.range (algebraMap M P))) η ↔ lineField E η ≤ J := by
  constructor
  · rintro ⟨_,_,_,_,_,δ,c,hc,hf,_⟩
    exact (lineField_minimal hs.1 J).mpr ⟨δ,c,hc,hf⟩
  intro hj
  let U := adjoin J (Set.range (algebraMap M P))
  obtain ⟨hg',hf,⟨π⟩⟩ := small_composite J ρ hi
  obtain ⟨e,_⟩ := base_change_equiv (IsScalarTower.toAlgHom E M P) hg hi
  refine line_index J U π (ρ.trans e.symm) ?_ hs hj
  intro h
  apply hn
  intro x
  exact h ⟨algebraMap M P x,subset_adjoin J _ ⟨x,rfl⟩⟩

theorem minimal_line :
    let J := lineField E η
    LineDescended J (adjoin J (Set.range (algebraMap M P))) η :=
  (minimal_line_iff ρ hi hg hn hs _).mpr le_rfl

end Septic
