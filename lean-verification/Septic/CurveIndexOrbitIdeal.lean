import Septic.CurveIndexOrbitEquation
import Septic.CurveIndexOrbitWeights
import Septic.CurveIndexOrbitBase
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Записка 04. §4. Идеал пяти коэффициентов и его универсальное свойство. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R S : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [CommRing S]
    {j : ℕ} {a b : R} {t : Fin 7 → R} {s : M}
variable [Algebra k R]

abbrev RootVars (k : Type) [Field k] := MvPolynomial (Fin 7) k

noncomputable def rootCoeff (k : Type) [Field k] (n : ℕ) : RootVars k :=
  (orderedPoly MvPolynomial.X).coeff n

def missing (j n : ℕ) := 0 < n ∧ n < 7 ∧ n ≠ j

noncomputable def sparseIdeal (k : Type) [Field k] (j : ℕ) : Ideal (RootVars k) :=
  Ideal.span (rootCoeff k '' {n | missing j n})

theorem sparseIdeal_le {I : Ideal (RootVars k)} :
    sparseIdeal k j ≤ I ↔ ∀ n, missing j n → rootCoeff k n ∈ I := by
  rw [sparseIdeal,Ideal.span_le]
  exact ⟨fun h n hn => h ⟨n,hn,rfl⟩,by rintro h _ ⟨n,hn,rfl⟩;exact h n hn⟩

theorem coeff_image (f : RootVars k →ₐ[k] R) (n : ℕ) :
    f (rootCoeff k n) = (orderedPoly (fun i => f (MvPolynomial.X i))).coeff n := by
  change f.toRingHom ((orderedPoly MvPolynomial.X).coeff n) = _
  rw [← coeff_map,ordered_map]
  rfl

theorem coeff_eval (t : Fin 7 → R) (n : ℕ) :
    MvPolynomial.aeval t (rootCoeff k n) = (orderedPoly t).coeff n := by
  rw [coeff_image]
  simp

theorem sparse_vanish (he : orderedPoly t = sparse j a b) :
    sparseIdeal k j ≤ RingHom.ker (MvPolynomial.aeval t : RootVars k →ₐ[k] R) := by
  apply sparseIdeal_le.mpr
  rintro n ⟨hn,hl,hh⟩
  rw [RingHom.mem_ker,coeff_eval,he,sparse_coeff,if_neg hl.ne,if_neg hh,if_neg hn.ne']
  simp

theorem sparse_of_vanish [Nontrivial R]
    (h : ∀ n, missing j n → (orderedPoly t).coeff n = 0)
    (hj : j = 1 ∨ j = 2) :
    orderedPoly t = sparse j ((orderedPoly t).coeff j) ((orderedPoly t).coeff 0) := by
  ext n
  rw [sparse_coeff]
  by_cases hn : n = 0
  · simp [hn,show 0 ≠ j by omega]
  by_cases he : n = j
  · simp [he,show j ≠ 0 by omega,show j ≠ 7 by omega]
  rw [if_neg hn,if_neg he,add_zero,add_zero]
  split
  · next hh => rw [hh,ordered_top]
  next hh =>
    rcases lt_or_gt_of_ne hh with hl|hl
    · exact h n ⟨by omega,hl,he⟩
    exact coeff_eq_zero_of_natDegree_lt (by rw [ordered_degree];exact hl)

end Septic.CurveIndex
