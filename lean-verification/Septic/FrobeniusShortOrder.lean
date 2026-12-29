import Septic.FrobeniusSmallDegree
import Septic.FrobeniusTame
import Septic.FrobeniusCritical

/-! Записка 54. §4. Дифференциал параметра степени не более двух в каждом конечном слое. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)

omit [CharP M 17] [IsAlgClosed F] in
theorem shift_trans (ht : Transcendental F t) (a : F) :
    Transcendental F (t - algebraMap F M a) :=
  fun ha => ht (by simpa using ha.add (isAlgebraic_algebraMap a))

include h ht hd

theorem short_separating : t ∉ pBase F M := by
  intro hn
  obtain ⟨y,_,rfl⟩ := mem_powers.mp hn
  have hy : Transcendental F y := fun he => ht (he.pow 17)
  letI := finite_parameter h.fg h.trdeg hy
  have hp : 0 < finrank F⟮y⟯ M := finrank_pos
  rw [power_tower hy] at hd
  omega

omit hd in
theorem short_order (hv : CurvePlace F v) (hz : v (t - algebraMap F M a) < 1) :
    0 < placeOrder v (t - algebraMap F M a) ∧
    placeOrder v (t - algebraMap F M a) ≤ (finrank F⟮t⟯ M : ℤ) := by
  have hn : t - algebraMap F M a ≠ 0 :=
    sub_ne_zero.mpr fun hh => ht (hh.symm ▸ isAlgebraic_algebraMap a)
  have he := index_le h (shift_trans ht a) hv hz
  rw [shifted_degree] at he
  exact ⟨(order_pos v hn).mpr hz,he⟩

theorem short_difference (hv : CurvePlace F v) (hz : v (t - algebraMap F M a) < 1)
    (hn : d ≠ 0) :
    placeOrder v (d t) - placeOrder v (d (localParameter v)) =
      placeOrder v (t - algebraMap F M a) - 1 := by
  have he := short_order h ht hv hz
  have hm : (placeOrder v (t - algebraMap F M a) : M) ≠ 0 := by
    rcases (show placeOrder v (t - algebraMap F M a) = 1 ∨
      placeOrder v (t - algebraMap F M a) = 2 by omega) with hu|hu
    · rw [hu,Int.cast_one]
      exact one_ne_zero
    · rw [hu,Int.cast_ofNat]
      exact two_ne M
  simpa only [map_sub,d.map_algebraMap,sub_zero] using tame_order h hv hv.parameter hn hm

end Septic.Frobenius
