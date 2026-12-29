import Septic.EvenFibers

/-! Записка 51. Первая оценка (4) с учётом возможного чётного слоя над бесконечностью. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hx : Transcendental F x)
include h hx

theorem finite_even_bound {U : Finset (Option F)} (hu : ↑U ⊆ evenValues F x) :
    (U.card : ℤ) * finrank F⟮x⟯ M ≤
      4 * (finrank F⟮x⟯ M : ℤ) + 4*(gapGenus F M : ℤ) - 4 := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨S,hs,hc,he⟩ := h.ramification_support hd hx
  have hh := sum_le_sum (s:=S) (fun v hv => even_local h hx hd (hs v hv) hu)
  rw [← mul_sum,he,h.canonical_eq hd,sum_comm] at hh
  have he' (a) (ha : a ∈ U) := even_support h hx hd
    (hu (show a ∈ (U : Set (Option F)) from ha)) hs hc
  rw [sum_congr rfl he',sum_const,nsmul_eq_mul] at hh
  omega

theorem even_bound :
    (evenValues F x).Finite ∧
    ((evenValues F x).ncard : ℤ) * finrank F⟮x⟯ M ≤
      4 * (finrank F⟮x⟯ M : ℤ) + 4*(gapGenus F M : ℤ) - 4 := by
  letI : FiniteDimensional F⟮x⟯ M := finite_parameter h.fg h.trdeg hx
  have hn : 0 < finrank F⟮x⟯ M := finrank_pos
  have hf : (evenValues F x).Finite := by
    by_contra hi
    obtain ⟨U,hu,he⟩ := (show (evenValues F x).Infinite from hi).exists_subset_card_eq
      (4*finrank F⟮x⟯ M+4*gapGenus F M)
    have hh := finite_even_bound h hx hu
    have hu' := Nat.le_mul_of_pos_right U.card hn
    have hv : (U.card : ℤ) ≤ (U.card : ℤ) * finrank F⟮x⟯ M := by exact_mod_cast hu'
    omega
  refine ⟨hf,?_⟩
  have he := finite_even_bound h hx (U:=hf.toFinset) (by simp)
  rwa [Set.ncard_eq_toFinset_card _ hf]

end Septic.Parameters
