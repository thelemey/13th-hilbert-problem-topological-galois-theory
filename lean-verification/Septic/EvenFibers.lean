import Septic.LineFiber
import Septic.GenusCanonical

/-! Записка 51. Чётный слой целиком лежит в носителе ветвления и даёт не меньше половины степени. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}

def evenValues (F : Type) [Field F] [Algebra F M] (x : M) : Set (Option F) :=
  {a | ∀ v, CurvePlace F v → 2 ∣ mult x a v}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hx : Transcendental F x)
    (hd : d ≠ 0)
include h hx

theorem even_degree (ha : a ∈ evenValues F x) : 2 ∣ finrank F⟮x⟯ M := by
  obtain ⟨S,hs⟩ := fiber_support h hx a
  rw [← hs.degree]
  exact dvd_sum (fun v hv => ha v ((hs.mem v).mp hv).1)

include hd

theorem even_support (ha : a ∈ evenValues F x)
    (hs : ∀ v ∈ S, CurvePlace F v)
    (hc : ∀ v, CurvePlace F v → ramificationTerm d x v ≠ 0 → v ∈ S) :
    ∑ v ∈ S, (mult x a v : ℤ) = finrank F⟮x⟯ M := by
  obtain ⟨T,ht⟩ := fiber_support h hx a
  have he : T ⊆ S := by
    intro v hv
    obtain ⟨hv',hh⟩ := (ht.mem v).mp hv
    have hu := ha v hv'
    apply hc v hv'
    rw [mult_term h hv' hd hh]
    omega
  rw [← ht.degree,Nat.cast_sum]
  symm
  refine sum_subset he fun v hv hn => ?_
  have hh : ¬ 0 < mult x a v := fun h' => hn ((ht.mem v).mpr ⟨hs v hv,h'⟩)
  omega

theorem even_local (hv : CurvePlace F v) {U : Finset (Option F)} (hu : ↑U ⊆ evenValues F x) :
    ∑ a ∈ U, (mult x a v : ℤ) ≤ 2 * ramificationTerm d x v := by
  obtain ⟨a,ha⟩ := mult_exists h hv hx
  have he : 0 ≤ ramificationTerm d x v := h.ramification_nonneg hv hd hx
  have hz (b) (hb : b ≠ a) : (mult x b v : ℤ) = 0 := by
    have hn : ¬ 0 < mult x b v := fun h' => hb (mult_unique hv hx h' ha)
    omega
  by_cases hh : a ∈ U
  · have h₀ := hu (show a ∈ (U : Set (Option F)) from hh) v hv
    rw [sum_eq_single_of_mem a hh (fun b _ hb => hz b hb),mult_term h hv hd ha]
    omega
  rw [sum_eq_zero (fun b hb => hz b (fun h' => hh (h' ▸ hb)))]
  omega

end Septic.Parameters
