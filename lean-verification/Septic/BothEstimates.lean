import Septic.EqualDegrees

/-! Записка 51. Формула (4) с независимостью степени и множеств от выбора метки. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}

structure Estimates (F : Type) [Field F] [Algebra F M] (X : Label → M) (i : Label) : Prop where
  moving : ∀ j, Transcendental F (X j)
  degree : ∀ j, finrank F⟮X j⟯ M = finrank F⟮X i⟯ M
  even_eq : ∀ j, evenValues F (X j) = evenValues F (X i)
  poles_eq : ∀ j, poleImages F X j = poleImages F X i
  even_fin : (evenValues F (X i)).Finite
  poles_fin : (poleImages F X i).Finite
  even_card : ((evenValues F (X i)).ncard : ℤ) * finrank F⟮X i⟯ M ≤
    4 * (finrank F⟮X i⟯ M : ℤ) + 4*(gapGenus F M : ℤ) - 4
  poles_card : (poleImages F X i).ncard ≤ 7 * finrank F⟮X i⟯ M
  even : (evenValues F (X i)).Nonempty → 2 ∣ finrank F⟮X i⟯ M

theorem estimates [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (r : Moves F X) (hm : ∃ j, Transcendental F (X j)) (i : Label) : Estimates F X i := by
  obtain ⟨j,hj⟩ := hm
  have hx (l) : Transcendental F (X l) := by
    obtain ⟨σ,he⟩ := (r.transport j l).1
    rw [← he]
    exact trans_image σ hj
  have hd (l) : finrank F⟮X l⟯ M = finrank F⟮X i⟯ M := by
    obtain ⟨σ,he⟩ := (r.transport i l).1
    rw [← he]
    exact degree_image h σ (hx i)
  obtain ⟨hv,hv'⟩ := even_bound h (hx i)
  obtain ⟨hb,hb'⟩ := pole_images_bound h hx (fun l => (hd l).le) i
  exact ⟨hx,hd,fun l => Set.Subset.antisymm (r.transport l i).2.1 (r.transport i l).2.1,
    fun l => Set.Subset.antisymm (r.transport l i).2.2 (r.transport i l).2.2,
    hv,hb,hv',hb',fun ⟨_,ha⟩ => even_degree h (hx i) ha⟩

end Septic.Parameters
