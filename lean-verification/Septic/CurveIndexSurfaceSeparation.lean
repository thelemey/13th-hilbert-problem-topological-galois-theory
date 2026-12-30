import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Записка 04. §7. Отделение минимальной компоненты конуса степенями переменной гомотетии. -/
namespace Septic.CurveIndex
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S] {I P : Ideal R} {u : R}

theorem prime_separation (hP : P.IsPrime) (hI : I ≤ P) (hu : u ∉ P)
    (h : P ≤ I ⊔ Ideal.span {u}) (φ : R →+* S[X]) (hz : I ≤ RingHom.ker φ)
    (hv : X ∣ φ u) : P ≤ RingHom.ker φ := by
  have hd (n : ℕ) : ∀ a ∈ P, X^n ∣ φ a := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp (h ha)
      obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hc
      have hh : u*d ∈ P := (Submodule.add_mem_iff_right P (hI hb)).mp ha
      rw [map_add,RingHom.mem_ker.mp (hz hb),zero_add,map_mul,pow_succ']
      exact mul_dvd_mul hv (ih d ((hP.mem_or_mem hh).resolve_left hu))
  intro a ha
  apply RingHom.mem_ker.mpr
  ext n
  exact (X_pow_dvd_iff.mp (hd (n+1) a ha) n (Nat.lt_succ_self _)).trans (coeff_zero _).symm

theorem prime_by_cut (h : (I ⊔ Ideal.span {u}).IsPrime)
    (hn : ∀ P ∈ I.minimalPrimes, u ∉ P)
    (φ : R →+* S[X]) (he : RingHom.ker φ = I) (hv : X ∣ φ u) : I.IsPrime := by
  letI := h
  obtain ⟨P,hP,hp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left : I ≤ I ⊔ Ideal.span {u})
  have hl := prime_separation hP.1.1 hP.1.2 (hn P hP) hp φ he.ge hv
  have eq : I = P := le_antisymm hP.1.2 (hl.trans he.le)
  exact eq.symm ▸ hP.1.1

end Septic.CurveIndex
