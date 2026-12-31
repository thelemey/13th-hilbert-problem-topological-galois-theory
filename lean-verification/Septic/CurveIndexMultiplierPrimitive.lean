import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Записка 04. §2, лемма 3. Примитивный набор координат и его однозначность над факториальным кольцом. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical nonZeroDivisors
variable {R E I : Type} [CommRing R] [IsDomain R] [Field E] [Algebra R E]
    [IsFractionRing R E] [Fintype I] {x y : I → R}

def PrimitiveValues (x : I → R) : Prop := ∀ d : R, (∀ i, d ∣ x i) → IsUnit d

theorem primitive_clear [Nonempty I] [NormalizedGCDMonoid R] (u : I → E)
    (hu : ∀ i, u i ≠ 0) : ∃ (d : E) (x : I → R), d ≠ 0 ∧ PrimitiveValues x ∧
      ∀ i, u i = d * algebraMap R E (x i) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ u
  choose z hz using hb
  obtain ⟨x,hx,hg⟩ := Finset.extract_gcd z univ_nonempty
  have hn : algebraMap R E b.val ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero b.property ((IsFractionRing.injective R E) (h.trans (map_zero _).symm))
  let d := algebraMap R E (univ.gcd z) / algebraMap R E b.val
  have he (i) : u i = d * algebraMap R E (x i) := by
    have hh := hz i
    rw [hx i (mem_univ i),map_mul,Algebra.smul_def] at hh
    unfold d
    rw [div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ hn]
  refine ⟨d,x,?_,?_,he⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    intro hd
    exact hu i ((he i).trans (by rw [hd,zero_mul]))
  intro t ht
  apply isUnit_of_dvd_one
  rw [← hg]
  exact dvd_gcd fun i _ => ht i

end Septic.CurveIndex
