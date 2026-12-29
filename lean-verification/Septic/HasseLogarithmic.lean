import Septic.HasseRamification
import Septic.FrobeniusTame
import Septic.FrobeniusShortOrder
import Septic.RegularTrace

/-! Записка 55. §4. Порядок дифференцирования δ с δt = t в конечных и бесконечных слоях. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius Ninety
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {a : k} {D : ℕ}
variable [IsAlgClosed k] [CharP k 17] [CharP M 17] {z : Label → M}
    (m : Cover k t z) {d : Derivation k M M} (hd : d t = t)

include m

theorem Cover.separating : t ∉ pBase k M := by
  obtain ⟨v,hv,ht⟩ := pole_exists m.properties.1 m.trans
  have he := (m.infinite (w:=⟨v,hv⟩) ht).2.1
  intro hn
  obtain ⟨u,_,hu⟩ := mem_powers.mp hn
  rw [← hu,p_order,Nat.cast_ofNat] at he
  omega

theorem Cover.euler_exists : ∃ d : Derivation k M M, d t = t := by
  obtain ⟨d,hd⟩ := normalized_derivation m.properties.1 m.separating
  exact ⟨t • d,by rw [Derivation.smul_apply,hd,smul_eq_mul,mul_one]⟩

include hd

omit [CharP M 17] [CharP k 17] [IsAlgClosed k] in
theorem Cover.euler_nonzero : d ≠ 0 := by
  intro hz
  exact m.trans (hd ▸ (by rw [hz];exact isAlgebraic_zero : IsAlgebraic k (d t)))

theorem Cover.delta_finite (hv : Value w t a) :
    placeOrder w.val (d (localParameter w.val)) =
      placeOrder w.val t + 1 - placeOrder w.val (t-algebraMap k M a) := by
  have he := (m.finite_index hv).2.1
  have hu := rootMultiplicity_le_one_of_separable (disc_separable k) a
  have hm : (placeOrder w.val (t-algebraMap k M a) : M) ≠ 0 := by
    rcases (show placeOrder w.val (t-algebraMap k M a) = 1 ∨
      placeOrder w.val (t-algebraMap k M a) = 2 by omega) with hh|hh
    · rw [hh,Int.cast_one]
      exact one_ne_zero
    · rw [hh,Int.cast_ofNat]
      exact two_ne M
  have hh := tame_order m.properties.1 w.property w.property.parameter (m.euler_nonzero hd) hm
  rw [map_sub,d.map_algebraMap,sub_zero,hd] at hh
  omega

theorem Cover.delta_infinite (hv : 1 < w.val t) :
    placeOrder w.val (d (localParameter w.val)) = 1 := by
  have hh := (m.infinite hv).2.1
  have hm : (placeOrder w.val t : M) ≠ 0 := by rw [hh];simp
  have he := tame_order m.properties.1 w.property w.property.parameter (m.euler_nonzero hd) hm
  rw [hd] at he
  omega

end Septic.HasseWitt
