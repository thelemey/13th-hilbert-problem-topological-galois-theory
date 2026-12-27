import Septic.JetRing
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Записка 40, §5. Аффинное и локальное кольца конечных струй
канонически изоморфны. -/
namespace Septic
open Ideal IsLocalRing

variable {R : Type} [CommRing R] (m : Ideal R) [m.IsMaximal] (r : ℕ)

theorem local_jets :
    ∃ e : Jet m r ≃+* Jet (maximalIdeal (Localization.AtPrime m)) r,
      ∀ a : R, e (Ideal.Quotient.mk (m^(r+1)) a) =
        Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime m))^(r+1))
          (algebraMap R (Localization.AtPrime m) a) := by
  let L := Localization.AtPrime m
  let j := algebraMap R L
  let I := m^(r+1)
  let J := (maximalIdeal L)^(r+1)
  let q := Ideal.Quotient.mk I
  let Q := Ideal.Quotient.mk J
  have hj : I.map j = J := by
    unfold I J j
    rw [Ideal.map_pow,Localization.AtPrime.map_eq_maximalIdeal]
  have hu (x : m.primeCompl) : IsUnit (q x) := by
    apply jet_unit m r
    change Ideal.Quotient.mk m x.val ≠ 0
    exact fun h => (Ideal.mem_primeCompl_iff.mp x.property) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let h : L →+* Jet m r := IsLocalization.lift hu
  have hh (a : R) : h (j a) = q a := IsLocalization.lift_eq hu a
  have hk : J ≤ RingHom.ker h := by
    rw [← hj,Ideal.map_le_iff_le_comap]
    intro a ha
    change h (j a) = 0
    rw [hh]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let g := Ideal.Quotient.lift J h (fun _ hx => RingHom.mem_ker.mp (hk hx))
  let f := Ideal.quotientMap J j (Ideal.map_le_iff_le_comap.mp hj.le)
  have he (a : R) : f (q a) = Q (j a) := rfl
  refine ⟨RingEquiv.ofRingHom f g ?_ ?_,he⟩
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext m.primeCompl
    ext a
    change f (h (j a)) = Q (j a)
    rw [hh,he]
  · apply Ideal.Quotient.ringHom_ext
    ext a
    exact hh a

end Septic
