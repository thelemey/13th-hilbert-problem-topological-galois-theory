import Septic.QuarterCurve
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! Записка 49, §1. Непостоянство модуля модели Вейерштрасса.
После сокращения на b^6 полиномиальная связь при b=0 даёт 0=256. -/
namespace Septic.Quarter
open Polynomial IntermediateField
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [CharZero F] [Algebra k F] {b d : F}

omit [CharZero k] [IsAlgClosed k] in
theorem parameter (hd : d ∉ Set.range (algebraMap k F)) :
    ∃ b : F, b * (1-d) = 4 ∧ b ∉ Set.range (algebraMap k F) := by
  have hn : 1-d ≠ 0 := sub_ne_zero.mpr (fun h => hd ⟨1,(map_one _).trans h⟩)
  let b := 4/(1-d)
  have he : b*(1-d) = 4 := div_mul_cancel₀ _ hn
  have hb : b ≠ 0 := div_ne_zero (by norm_num) hn
  refine ⟨b,he,?_⟩
  rintro ⟨a,ha⟩
  apply hd
  refine ⟨1-4/a,?_⟩
  rw [map_sub,map_one,map_div₀,map_ofNat,ha]
  rw [sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add,eq_div_iff hb,mul_comm]
  exact he

omit [CharZero k] [IsAlgClosed k] [CharZero F] in
theorem constants (hb : b ∉ Set.range (algebraMap k F)) : b ≠ 0 ∧ b ≠ 4 :=
  ⟨fun h => hb ⟨0,(map_zero _).trans h.symm⟩,
   fun h => hb ⟨4,(map_ofNat _ _).trans h.symm⟩⟩

omit [CharZero k] [IsAlgClosed k] [Algebra k F] in
theorem j_identity (hb : b ≠ 0) [(curve b).IsElliptic] :
    (curve b).j * (b*(b-4)) = 256*(b*(b-4)+1)^3 := by
  apply mul_left_cancel₀ (mul_ne_zero (show (16 : F) ≠ 0 by norm_num) (pow_ne_zero 6 hb))
  linear_combination j_relation b

theorem j_transcendental (hb : b ∉ Set.range (algebraMap k F)) [(curve b).IsElliptic] :
    Transcendental k (curve b).j := by
  have hconst {z : F} (hz : IsAlgebraic k z) : z ∈ Set.range (algebraMap k F) := by
    have hh := mem_algebraicClosure_iff.mpr hz
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at hh
    exact mem_bot.mp hh
  intro hj
  obtain ⟨u,hu⟩ := hconst hj
  let w : k[X] := X*(X-4)
  let f : k[X] := C u*w-256*(w+1)^3
  have hn : f ≠ 0 := by
    intro he
    have hh := congrArg (eval (0 : k)) he
    norm_num [f,w] at hh
  apply hb
  apply hconst
  refine ⟨f,hn,?_⟩
  simp only [f,w,map_sub,map_mul,map_add,map_pow,aeval_X,aeval_C,map_ofNat,map_one,hu]
  exact sub_eq_zero.mpr (j_identity (constants hb).1)

end Septic.Quarter
