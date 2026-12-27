import Septic.GeneratedTensor
import Septic.DiagonalModel
import Septic.ProductInside
import Septic.CurveAction
import Septic.RelativeDegree

/-! Лемма 3 записки 41. При отсутствии новых констант над полем
кривой C диагональное действие даёт один шаг над полем поверхности B.
Все поля реализованы в заданном алгебраически замкнутом поле. -/
namespace Septic.Curve
open IntermediateField Module
open scoped IntermediateField

variable {B C E M Ω : Type} [Field B] [Field C] [Field E] [Field M] [Field Ω]
    [Algebra B E] [Algebra B M] [Algebra E M] [IsScalarTower B E M]
    [Algebra C B] [Algebra C E] [Algebra C M] [IsScalarTower C B M] [IsScalarTower C E M]
    [Algebra M Ω] [IsAlgClosed Ω] [CharZero C] [CharZero B] [IsGalois E M]

set_option maxHeartbeats 600000 in
theorem diagonal_step (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    [Algebra E Ω] [Algebra B Ω] [Algebra C Ω]
    [IsScalarTower E M Ω] [IsScalarTower B M Ω] [IsScalarTower C M Ω]
    (π : A7 ≃* (M ≃ₐ[E] M))
    (hb : algebraicClosure B E = ⊥) (hm : NewAlgebraic B E M)
    (hc : algebraicClosure C E = ⊥) (hn : ¬NewAlgebraic C E M) (ha : HasAction C) :
    ∃ (T : IntermediateField M Ω) (R : IntermediateField E T),
      MeetInBase E M R T ∧ adjoin R (Set.range (algebraMap M T)) = ⊤ ∧
      (∃ z : R, IsAlgebraic B (z : T) ∧ E⟮z⟯ = ⊤) ∧ ∃ x : T, x ∉ R ∧ IsAlgebraic C x := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨D,_,_,_,β,hβ⟩ := ha
  have hr := relative_trivial hc hn
  obtain ⟨T,e,_,_⟩ := tensor_inside hr (IsAlgClosed.lift : D →ₐ[C] Ω)
  letI : IsScalarTower B E T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B M T,IsScalarTower.algebraMap_apply B E M,
      IsScalarTower.algebraMap_apply E M T]
  obtain ⟨R,_,hi,hg,_,_,hz⟩ := diagonal_model e π β hβ
  have ht : GeneratedOver B E M := (relative_full hb π hm).2.2.1
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [tensor_degree e]; exact finrank_pos)
  letI : FiniteDimensional E T := FiniteDimensional.trans E M T
  letI : IsScalarTower C B T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply C M T,IsScalarTower.algebraMap_apply C B M,
      IsScalarTower.algebraMap_apply B M T]
  obtain ⟨w,hw,hg'⟩ := intermediate_primitive hb (ht.tensor e) R
  exact ⟨T,R,hi,hg,⟨w,hw.algHom (R.val.restrictScalars B),hg'⟩,hz⟩

end Septic.Curve
