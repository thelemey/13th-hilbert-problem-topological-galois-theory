import Septic.SmallIndex
import Septic.CubicStep

/-! Записка 41, §§8–9. После кубического или квадратичного
присоединения этап по-прежнему допустим и группа сохраняется. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

structure FullStage (L : IntermediateField K Ω) (E : IntermediateField k Ω) : Prop where
  tower : Tower K E
  inter : E ⊓ L.restrictScalars k = K

variable (s : FullStage L E) [IsGalois K L]
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))

include π in
theorem FullStage.small (s : FullStage L E) (B : IntermediateField E Ω)
    [FiniteDimensional E B] (hs : Step E (B.restrictScalars k)) (hb : finrank E B < 7) :
    FullStage L (B.restrictScalars k) := by
  haveI := stage_galois L s.tower.le
  have hi := small_meet _ B π hb
  refine ⟨s.tower.snoc hs,le_antisymm ?_
    (le_inf (s.tower.le.trans hs.le) (base_le L))⟩
  intro z hz
  have hm : z ∈ B ⊓ stageField L E :=
    ⟨hz.1,subset_adjoin E (L : Set Ω) hz.2⟩
  rw [hi] at hm
  obtain ⟨w,rfl⟩ := mem_bot.mp hm
  exact s.inter.le (show algebraMap E Ω w ∈ E ⊓ L.restrictScalars k from ⟨w.property,hz.2⟩)

variable [CharZero Ω] {z : Ω}

include π in
theorem FullStage.cubic (s : FullStage L E) (a b c : E)
    (h : z^3 + (a : Ω)*z^2 + (b : Ω)*z + (c : Ω) = 0) :
    FullStage L (E⟮z⟯.restrictScalars k) := by
  obtain ⟨hi,hb⟩ := cubic_bound a b c h
  letI := IntermediateField.adjoin.finiteDimensional hi
  exact s.small π _ (cubic_step a b c h) (hb.trans_lt (by decide))

include π in
theorem FullStage.quadratic (s : FullStage L E) (a b : E)
    (h : z^2 + (a : Ω)*z + (b : Ω) = 0) :
    FullStage L (E⟮z⟯.restrictScalars k) := by
  apply s.cubic π a b 0
  change z^3 + (a : Ω)*z^2 + (b : Ω)*z + (0 : Ω) = 0
  linear_combination z*h

end Septic
