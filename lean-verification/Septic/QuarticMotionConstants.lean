import Septic.QuarticMotionJacobian

/-! Записка 62. §3. Алгебраичность всех предельных значений уже над рациональными числами. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

open IntermediateField
variable [CharZero M]

theorem isolated (k : Type) [Field k] [Algebra k M] (h : Hamilton x) (hp : ∏ i, x i = -1)
    (hc : (univ.image x).card ≤ 4) (i : Label) : IsAlgebraic k (x i) := by
  by_contra hn
  have ht : Transcendental k (x i) := hn
  obtain ⟨d,hd⟩ := coordinates_of_independent (algebraicIndependent_iff_transcendental.mpr ht)
  have he : d 0 (x i) = 1 := hd 0 0
  exact zero_ne_one ((stationary (d 0) h hp hc i).symm.trans he)

theorem over_rat (h : Hamilton x) (hp : ∏ i, x i = -1)
    (hc : (univ.image x).card ≤ 4) (i : Label) : IsAlgebraic ℚ (x i) :=
  isolated ℚ h hp hc i

theorem over_closed (k : Type) [Field k] [Algebra k M] [IsAlgClosed k]
    (h : Hamilton x) (hp : ∏ i, x i = -1) (hc : (univ.image x).card ≤ 4) :
    ∃ t : Label → k, ∀ i, algebraMap k M (t i) = x i := by
  have hh (i : Label) : x i ∈ (⊥ : IntermediateField k M) := by
    rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)]
    exact mem_algebraicClosure_iff.mpr (isolated k h hp hc i)
  choose t ht using fun i => mem_bot.mp (hh i)
  exact ⟨t,ht⟩

end Septic.QuarticMotion
