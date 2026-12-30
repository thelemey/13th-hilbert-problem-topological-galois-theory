import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 58. §2. Оценка числа полиномиально независимых семейств с коэффициентами в заданном пространстве. -/
namespace Septic.Price
open MvPolynomial Finset Module
open scoped Classical
variable {k D ι J : Type} [Field k] [Field D] [Algebra k D] [Fintype J]
    {V W : Submodule k D} {p : MvPolynomial ι D}

def PolyIndependent (k : Type) [Field k] [Algebra k D] (u : J → MvPolynomial ι D) : Prop :=
  ∀ c : J → MvPolynomial ι k,
    ∑ i, MvPolynomial.map (algebraMap k D) (c i) * u i = 0 → ∀ i, c i = 0

theorem coefficient_bound [FiniteDimensional k V] {u : J → MvPolynomial ι D}
    (hu : PolyIndependent k u) (hv : ∀ i t, coeff t (u i) ∈ V) :
    Fintype.card J ≤ finrank k V := by
  let R := MvPolynomial ι k
  let S := MvPolynomial ι D
  let j := MvPolynomial.map (σ:=ι) (algebraMap k D)
  letI : Algebra R S := j.toAlgebra
  have hi : LinearIndependent R u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    exact hu c hc
  let b := Module.finBasis k V
  let y (i : Fin (finrank k V)) : S := C (b i).val
  let T := Submodule.span R (Set.range y)
  have he (z : D) (hz : z ∈ V) : (C z : S) ∈ T := by
    let a : V := ⟨z,hz⟩
    have hh : ∑ i, b.repr a i • (b i).val = z := by
      simpa only [map_sum,map_smul] using congrArg V.subtype (b.sum_repr a)
    rw [← hh,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul]
    have h := T.smul_mem (C (b.repr a i) : R)
      (show y i ∈ T from Submodule.subset_span (Set.mem_range_self i))
    change j (C (b.repr a i)) * y i ∈ T at h
    rw [show j (C (b.repr a i)) = C (algebraMap k D (b.repr a i)) from map_C _ _] at h
    exact h
  have hl : Submodule.span R (Set.range u) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [(u i).as_sum]
    apply Submodule.sum_mem
    intro t _
    have h := T.smul_mem (monomial t 1 : R) (he _ (hv i t))
    change j (monomial t 1) * C (coeff t (u i)) ∈ T at h
    rw [show j (monomial t 1) = monomial t 1 from by simp [j]] at h
    rw [monomial_eq,map_one,one_mul,mul_comm] at h
    rw [monomial_eq]
    exact h
  letI : Module.Finite R T := Module.Finite.span_of_finite R (Set.finite_range y)
  rw [← finrank_span_eq_card hi]
  exact (Submodule.finrank_mono hl).trans ((finrank_range_le_card (R:=R) y).trans_eq
    (Fintype.card_fin _))

end Septic.Price
