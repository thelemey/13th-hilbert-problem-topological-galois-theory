import Septic.TwoExternal

/-! Записка 43, §2. Конечность M/E обеспечивает выбор p,q в E
даже для кривой D, не содержащейся в E. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k F E M : Type} [Field k] [Field F] [Field E] [Field M]
    [Algebra k M] [Algebra F M] [CharZero F] [CharZero M]

theorem external_argument (E : Type) [Field E] [Algebra E M] [CharZero E]
    [Algebra.IsAlgebraic E M] (hl : Algebra.trdeg F M ≠ 0) :
    ∃ p : E, Transcendental F (algebraMap E M p) := by
  letI : Algebra.Transcendental F M := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    exact fun h => hl (trdeg_eq_zero_iff.mpr h)
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := F) (A := M)
  obtain ⟨d,hd⟩ := coordinates_of_independent
    (algebraicIndependent_iff_transcendental.mpr hx)
  by_contra! h
  have he (z : E) : d 0 (algebraMap E M z) = 0 :=
    zero_on_algebraic (d 0) (not_not.mp (h z))
  have hz : d 0 x = 0 := kills_algebraic _ he (Algebra.IsAlgebraic.isAlgebraic x)
  exact one_ne_zero ((show d 0 x = 1 by simpa using hd 0 0).symm.trans hz)

theorem external_arguments (E : Type) [Field E] [Algebra E M] [CharZero E]
    [Algebra.IsAlgebraic E M] {D : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3) :
    ∃ p q : E, Transcendental D (algebraMap E M p) ∧
      Transcendental D⟮algebraMap E M p⟯ (algebraMap E M q) := by
  rw [← trdeg_add_eq k D,hd] at hm
  obtain ⟨p,hp⟩ := external_argument E (show Algebra.trdeg D M ≠ 0 by
    intro he; rw [he] at hm; norm_num at hm)
  have hl : Algebra.trdeg D⟮algebraMap E M p⟯ M ≠ 0 := by
    intro he
    rw [trdeg_step_external hp,he] at hm
    norm_num at hm
  obtain ⟨q,hq⟩ := external_argument E hl
  exact ⟨p,q,hp,hq⟩

end Septic
