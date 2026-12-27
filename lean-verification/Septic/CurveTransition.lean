import Septic.CurveDiagonal
import Septic.CurveStage
import Septic.CurveTransport

/-! Записка 41, лемма 3. На этапе с сохранённой группой
достаточно не более одного шага для появления нового элемента
над выбранным полем кривой C. -/
namespace Septic.Curve
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L]

set_option maxHeartbeats 600000 in
theorem reach (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    {B C : IntermediateField k E} (le : C ≤ B) (hd : Algebra.trdeg k B = 2)
    (hb : algebraicClosure B E = ⊥) (hm : NewAlgebraic B E (stageField L E))
    (hc : algebraicClosure C E = ⊥) (ha : HasAction C) :
    ∃ F : IntermediateField k Ω, (F = E ∨ Step E F) ∧ FullStage L F ∧
      ∃ x ∈ stageField L F, x ∉ F ∧ IsAlgebraic C x := by
  let M := stageField L E
  letI : IsGalois E M := stage_galois L s.tower.le
  by_cases hn : NewAlgebraic C E M
  · obtain ⟨x,hx,hx'⟩ := hn
    refine ⟨E,Or.inl rfl,s,x,x.property,?_,hx'.algHom (IsScalarTower.toAlgHom C M Ω)⟩
    exact fun h => hx (mem_bot.mpr ⟨⟨x,h⟩,Subtype.ext rfl⟩)
  let a := (inclusion le).toAlgebra
  letI : Algebra C B := a
  letI : SMul C B := a.toSMul
  letI : IsScalarTower C B M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨T,R,hi,hg,⟨z,hz,hgen⟩,x,hx,halg⟩ := diagonal_step Ω π hb hm hc hn ha
  let et := T.algebra' (R' := E)
  let ct := T.algebra' (R' := C)
  letI : Algebra E T := et
  letI : Algebra C T := ct
  letI : SMul E T := et.toSMul
  letI : SMul C T := ct.toSMul
  letI : IsScalarTower E T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower C T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs := step_inside (Ω := Ω) R B hd hz hgen
  exact ⟨_,Or.inr hs,full_inside s R hi hs,algebraMap T Ω x,new_inside R hg x,
    fun h => hx (inside_mem.mp h),halg.algHom (IsScalarTower.toAlgHom C T Ω)⟩

end Septic.Curve
