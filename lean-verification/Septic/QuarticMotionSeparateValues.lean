import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Fintype.Prod

/-! Записка 62. §9. Одно ненулевое условие на базе обеспечивает различимость всех сопряжённых значений. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R S B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k]

theorem separate_values [Nontrivial R] [IsDomain B] [Algebra.IsIntegral R B] {I : Type} [Finite I]
    {u : I → B} (hu : Injective u) :
    ∃ r : R, r ≠ 0 ∧ ∀ (T : Type) [Field T] (f : B →+* T),
      f (algebraMap R B r) ≠ 0 → Injective (fun i => f (u i)) := by
  let J := {p : I × I // p.1 ≠ p.2}
  letI := Fintype.ofFinite J
  let d : J → B := fun p => u p.val.1 - u p.val.2
  have hd : (∏ p, d p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr (hu.ne p.property)
  obtain ⟨r,hr,c,he⟩ := (Algebra.IsIntegral.isIntegral (R:=R) (∏ p, d p)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hd)
  refine ⟨r,hr,fun T _ f hf i j hij => ?_⟩
  by_contra hn
  let p : J := ⟨(i,j),hn⟩
  rw [he,map_mul,map_prod] at hf
  have hh := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hf) p (Finset.mem_univ _)
  exact hh ((map_sub f _ _).trans (sub_eq_zero.mpr hij))

end Septic.QuarticMotion
