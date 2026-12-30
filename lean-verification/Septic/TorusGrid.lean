import Septic.TorusUltraSubfield
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Записка 57. §5. Ультрафильтр на сетке kⁿ с алгебраически независимыми над M координатами. -/
namespace Septic.Torus
open Filter MvPolynomial
open scoped Classical

namespace Ultra
variable (k M : Type) [Field k] [Field M] [Algebra k M] (ι : Type)

def gridFilter : Filter (ι → k) where
  sets := {s | ∃ P : MvPolynomial ι M, P ≠ 0 ∧
    ∀ x, eval (algebraMap k M ∘ x) P ≠ 0 → x ∈ s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro a b ⟨P,hP,h⟩ hab
    exact ⟨P,hP,fun x hx => hab (h x hx)⟩
  inter_sets := by
    rintro a b ⟨P,hP,h⟩ ⟨Q,hQ,g⟩
    refine ⟨P*Q,mul_ne_zero hP hQ,fun x hx => ?_⟩
    rw [map_mul] at hx
    exact ⟨h x (left_ne_zero_of_mul hx),g x (right_ne_zero_of_mul hx)⟩

theorem grid_ne [Infinite k] : (gridFilter k M ι).NeBot := by
  apply Filter.neBot_iff.mpr
  intro he
  have hh : ∅ ∈ gridFilter k M ι := by rw [he];trivial
  obtain ⟨P,hP,h⟩ := hh
  refine hP (MvPolynomial.funext_set _
    (fun _ => Set.infinite_range_of_injective (algebraMap k M).injective) fun x hx => ?_)
  obtain ⟨z,rfl⟩ := Set.range_piMap _ ▸ hx
  rw [map_zero]
  exact Classical.byContradiction (h z)

theorem grid_exists [Infinite k] :
    ∃ U : Ultrafilter (ι → k), ∀ P : MvPolynomial ι M, P ≠ 0 →
      ∀ᶠ x in (U : Filter (ι → k)), eval (algebraMap k M ∘ x) P ≠ 0 := by
  letI := grid_ne k M ι
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (gridFilter k M ι)
  exact ⟨U,fun P hp => hU (show {x | eval (algebraMap k M ∘ x) P ≠ 0} ∈ gridFilter k M ι from
    ⟨P,hp,fun _ h => h⟩)⟩

end Ultra

end Septic.Torus
