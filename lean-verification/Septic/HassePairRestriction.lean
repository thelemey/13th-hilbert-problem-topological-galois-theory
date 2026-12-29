import Septic.HassePairAmbient
import Septic.HassePermuting

/-! Записка 55. §6. Вычисление вычетов исходного поля F(a) внутри произвольного расширения. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField

theorem on_simple_base {F Ω M : Type} [Field F] [Field Ω] [Field M] [Algebra F Ω]
    {a : Ω} [Algebra F M] [Algebra F⟮a⟯ M] [IsScalarTower F F⟮a⟯ M]
    {V : ValuationSubring M} {k : Type} [Field k] [Algebra k (Resid V)]
    (hb : BaseResidue F⟮algebraMap F⟮a⟯ M (parameter F a)⟯ k V)
    (hl : BaseLifts F⟮algebraMap F⟮a⟯ M (parameter F a)⟯ k V) :
    BaseResidue F⟮a⟯ k V ∧ BaseLifts F⟮a⟯ k V := by
  let j := IsScalarTower.toAlgHom F F⟮a⟯ M
  have he : j.fieldRange = F⟮algebraMap F⟮a⟯ M (parameter F a)⟯ := by
    rw [AlgHom.fieldRange_eq_map,← top_parameter F a,adjoin_map,Set.image_singleton]
    rfl
  rw [← he] at hb hl
  constructor
  · intro x b hx
    exact hb ⟨j x,x,rfl⟩ b hx
  intro b
  obtain ⟨y,hy⟩ := hl b
  obtain ⟨x,hx⟩ := y.property
  refine ⟨x,?_⟩
  change Reduces V (j.toRingHom x) _
  rw [hx]
  exact hy

end Septic.HasseWitt
