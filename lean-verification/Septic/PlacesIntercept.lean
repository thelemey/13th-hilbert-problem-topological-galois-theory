import Septic.BertiniPencil
import Septic.FreeParameter

/-! Записка 59. §5. Независимость наклона и свободного члена общего сечения. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {F E M : Type} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : M} {f g : E}

theorem intercept_independent (hi : AlgebraicIndependent F ![f,g]) (ht : Transcendental E t) :
    AlgebraicIndependent F ![intercept t f g,t] := by
  let u := Sum.elim ![t] (algebraMap E M ∘ ![f,g])
  have hu : AlgebraicIndependent F u :=
    hi.sumElim_comp (algebraicIndependent_iff_transcendental.mpr ht)
  let s : Set (Fin 1 ⊕ Fin 2) := {Sum.inl 0,Sum.inr 1}
  let D := adjoin F (u '' s)
  have he : Transcendental D (algebraMap E M f) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (hu.transcendental_adjoin (s:=s) (i:=Sum.inr 0) (by simp [s]))
  have hx : t ∈ D := subset_adjoin F _ ⟨Sum.inl 0,by simp [s],rfl⟩
  have hy : algebraMap E M g ∈ D := subset_adjoin F _ ⟨Sum.inr 1,by simp [s],rfl⟩
  refine independent_pair_iff.mpr ⟨hu.transcendental (Sum.inl 0),?_⟩
  intro ha
  have hl : F⟮t⟯ ≤ D := adjoin_simple_le_iff.mpr hx
  have hh : IsAlgebraic D (intercept t f g) :=
    transport_algebraic (RingHom.id M) (fun a : F⟮t⟯ => algebraic_mem_of (hl a.property)) ha
  have hz := hh.sub (algebraic_mem_of (D.mul_mem hx hy))
  exact he (by simpa only [intercept,add_sub_cancel_right] using hz)

end Septic.Places
