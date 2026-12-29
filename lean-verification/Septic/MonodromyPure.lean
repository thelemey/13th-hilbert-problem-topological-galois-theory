import Septic.MonodromyRegularBase
import Septic.SepticZeroRank

/-! Записка 53. §10. Для нуля с чистыми коэффициентами постоянный случай исключается по теореме 1 записки 51. -/
namespace Septic.Monodromy
open IntermediateField Module
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {M P A B : IntermediateField k X} {ρ : A7 →* (X ≃ₐ[k] X)}
open Parameters Descent Quarter

variable (ha : Algebra.trdeg k A ≤ 2)
include ha

theorem pure_exclusion {F D : IntermediateField k X} (h : Ranks F D)
    (hf : F ≤ hull A) : ¬ D ≤ hull A := by
  intro hd
  have he := sup_le hf hd
  have hu : Algebra.trdeg k (↥(F ⊔ D)) ≤ Algebra.trdeg k (hull A) :=
    trdeg_le_of_injective (inclusion he) (inclusion he).injective
  have he' : Algebra.trdeg k (hull A) = Algebra.trdeg k A :=
    Curve.closure_dimension k (C:=A) (E:=X)
  rw [h.1,he'] at hu
  have := hu.trans ha
  norm_num at this

theorem pure_frame {F : Frame X} {d : X} {D : IntermediateField k X}
    (h : Ranks (parameterField k F d) D)
    (hf : ∀ i j, IsAlgebraic A (entries F i / entries F j))
    (hd : IsAlgebraic A d) (hb : B ≤ hull A) (M : IntermediateField k X) :
    ¬ D ≤ relativeBase M A ⊔ B := by
  intro he
  refine pure_exclusion ha h ?_ (he.trans (sup_le inf_le_right hb))
  exact enlarge_le (coordinates_le bot_le fun i j => mem_algebraicClosure_iff.mpr (hf i j))
    (mem_algebraicClosure_iff.mpr hd)

theorem pure_zero [CharZero X] [IsAlgClosed X] {F : Frame X} {a b c d r : X}
    {x y t : Label → X} (hm : Algebra.trdeg k X = 3)
    (hx : RootLabels a b c x) (h₃ : crossRank k x = 3)
    (he : GraphEq x y F.a F.b F.c F.e) (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y))
    (hf : ∀ i j, IsAlgebraic A (entries F i / entries F j))
    (hd : IsAlgebraic A d) (hb : B ≤ hull A) (M : IntermediateField k X) :
    ¬ crossField k t ≤ relativeBase M A ⊔ B :=
  pure_frame ha (zero_rank (B:=F) hm hx h₃ he h hy) hf hd hb M

end Septic.Monodromy
