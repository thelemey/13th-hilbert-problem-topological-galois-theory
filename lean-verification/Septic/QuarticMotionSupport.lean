import Septic.QuarticMotionMoments

/-! Записка 62. §3. Не менее четырёх ненулевых значений в любом ненулевом гамильтоновом пределе. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

variable [CharZero M]

theorem nonzero_support (h : Hamilton x) (hi : ∃ i, x i ≠ 0) :
    4 ≤ ((univ.image x).erase 0).card := by
  obtain ⟨i,hi⟩ := hi
  by_contra! hc
  apply hi
  apply vanish_on (p:=id) (s:=(univ.image x).erase 0)
  · exact fun j hj => mem_erase.mpr ⟨hj,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  intro j hj
  have hh : j < 3 := by omega
  have hu : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hu with rfl|rfl|rfl
  · simpa only [id_eq,pow_zero,mul_one] using h.1
  · simpa only [id_eq,pow_one,sq] using h.2.1
  simp only [id_eq,show ∀ z : M, z*z^2 = z^3 from fun z => by ring,h.2.2]

theorem four_nonzero (h : Hamilton x) (hi : ∃ i, x i ≠ 0) (hc : (univ.image x).card ≤ 4) :
    (univ.image x).card = 4 ∧ ∀ i, x i ≠ 0 := by
  have hh := nonzero_support h hi
  have he := (card_le_card (erase_subset 0 (univ.image x)))
  refine ⟨by omega,fun i heq => ?_⟩
  have ht := card_erase_lt_of_mem (show (0:M) ∈ univ.image x from
    mem_image.mpr ⟨i,mem_univ _,heq⟩)
  omega

end Septic.QuarticMotion
