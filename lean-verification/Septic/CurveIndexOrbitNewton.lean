import Septic.CurveIndexOrbitVieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! Записка 04. §§4, 7. Тождества Ньютона по модулю произвольного идеала, включая пропуск пятой степени. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {j d : ℕ} {I : Ideal (RootVars k)}

variable [CharZero k]

theorem chosen_step (hj : j = 1 ∨ j = 2) (hd : chosen j d)
    (hh : ∀ i, i < d → chosen j i → esymm (Fin 7) k i ∈ I ∧ psum (Fin 7) k i ∈ I) :
    psum (Fin 7) k d ∈ I ↔ esymm (Fin 7) k d ∈ I := by
  have hn := hd.1
  have hu : IsUnit ((d : ℕ) : RootVars k) := by
    have hc : IsUnit (d:k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
    simpa only [map_natCast] using hc.map (algebraMap k (RootVars k))
  rw [psum_eq_mul_esymm_sub_sum _ _ d hn,Submodule.sub_mem_iff_left,
    I.unit_mul_mem_iff_mem ((isUnit_one.neg.pow (d+1)).mul hu)]
  apply I.sum_mem
  intro a ha
  obtain ⟨hl,hm⟩ := mem_filter.mp ha
  rw [mem_antidiagonal] at hl
  change 0 < a.1 ∧ a.1 < d at hm
  unfold chosen at hd
  by_cases he : a.1 = 7-j
  · have hh' := (hh a.2 (by omega) (by unfold chosen;omega)).2
    exact I.mul_mem_left _ hh'
  have hh' := (hh a.1 hm.2 (by unfold chosen;omega)).1
  exact I.mul_mem_right _ (I.mul_mem_left _ hh')

theorem chosen_equiv (hj : j = 1 ∨ j = 2)
    (h : (∀ i, chosen j i → esymm (Fin 7) k i ∈ I) ∨
      (∀ i, chosen j i → psum (Fin 7) k i ∈ I)) (hd : chosen j d) :
    esymm (Fin 7) k d ∈ I ∧ psum (Fin 7) k d ∈ I := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have he := chosen_step (I:=I) hj hd ih
    rcases h with ha|ha
    · exact ⟨ha d hd,he.mpr (ha d hd)⟩
    exact ⟨he.mp (ha d hd),ha d hd⟩

end Septic.CurveIndex
