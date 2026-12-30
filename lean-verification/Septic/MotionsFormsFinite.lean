import Septic.MotionsFormsInduction

/-! Записка 61. §6. Конечность морфизма аффинных конусов для однородной системы без общих проективных нулей. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}

theorem forms_finite_over [IsAlgClosed k]
    (h : ∀ x : I → k, (∀ j, aeval x (H j) = 0) → x = 0)
    (hd : ∀ j, 0 < d j) (hh : ∀ j, (H j).IsHomogeneous (d j))
    (A : Subalgebra k (MvPolynomial I k)) (ha : ∀ j, H j ∈ A) :
    Module.Finite A (MvPolynomial I k) := by
  obtain ⟨b,hb⟩ := power_variables h
  let L := restrictTotalDegree I k (∑ i, b i)
  have hl : L.FG := Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite k L))
  obtain ⟨S,hS⟩ := hl
  let U := Submodule.span A (↑S : Set (MvPolynomial I k))
  have hu : L ≤ U.restrictScalars k := by
    rw [← hS]
    exact Submodule.span_le.mpr fun _ hp => Submodule.subset_span hp
  have hm (j : J) (p) (hp : p ∈ U.restrictScalars k) : p * H j ∈ U.restrictScalars k := by
    rw [mul_comm]
    exact U.smul_mem (⟨_,ha j⟩ : A) hp
  refine ⟨S,eq_top_iff.mpr (fun P _ => ?_)⟩
  exact forms_induction hb hd hh hu hm P

theorem forms_finite [IsAlgClosed k]
    (h : ∀ x : I → k, (∀ j, aeval x (H j) = 0) → x = 0)
    (hd : ∀ j, 0 < d j) (hh : ∀ j, (H j).IsHomogeneous (d j)) :
    Module.Finite (Algebra.adjoin k (Set.range H)) (MvPolynomial I k) :=
  forms_finite_over h hd hh _ (fun j => Algebra.subset_adjoin (Set.mem_range_self j))

end Septic.Motions
