import Septic.NinetySpecial

/-! Записка 52. Выделение одной метки со значением λ и двух меток со значением 1. -/
namespace Septic.Ninety
open Finset Polynomial Equiv
open scoped Classical
variable {k : Type} [Field k] {l : k} {u : Label → k} {d a b i j r : Label}
    {H : Subgroup (Perm Label)} {T : Label → Finset (Label × Label)}

structure Layout (l : k) (u : Label → k) (d a b : Label) : Prop where
  diff : a ≠ b
  first : d ≠ a
  second : d ≠ b
  unit : ∀ i, u i = 1 ↔ i = a ∨ i = b
  special : ∀ i, u i = l ↔ i = d
  other : ∀ i, i ≠ d → i ≠ a → i ≠ b → u i = 0

theorem layout [CharZero k] (hl : Parameter l) (he : sevenPolynomial u = poly l 0) :
    ∃ d a b, Layout l u d a b := by
  have ha := fiber_card u 1
  have hd := fiber_card u l
  rw [he,hl.zero_fiber.2.1] at ha
  rw [he,hl.zero_fiber.2.2] at hd
  obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp ha
  obtain ⟨d,hd'⟩ := card_eq_one.mp hd
  have hu (i : Label) : u i = 1 ↔ i = a ∨ i = b := by
    simpa using (show i ∈ (univ.filter fun i => u i = 1) ↔ i ∈ ({a,b} : Finset Label)
      by rw [hab'])
  have ht (i : Label) : u i = l ↔ i = d := by
    simpa using (show i ∈ (univ.filter fun i => u i = l) ↔ i ∈ ({d} : Finset Label)
      by rw [hd'])
  have hn := mt (hu d).mpr (show u d ≠ 1 by rw [(ht d).mpr rfl]; exact hl.ne_one)
  refine ⟨d,a,b,hab,(not_or.mp hn).1,(not_or.mp hn).2,hu,ht,?_⟩
  intro i hi hj hr
  have hh : f l (u i) = 0 := by
    rw [← sub_zero (f l _),← eval_poly,← he]
    simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  exact (zero_set.mp hh).resolve_right (by rw [hu,ht]; tauto)

theorem Layout.options (h : Layout l u d a b) (i : Label) :
    u i = 0 ∨ u i = 1 ∨ u i = l := by
  rw [h.unit,h.special]
  by_cases hh : i = a ∨ i = b ∨ i = d
  · tauto
  exact Or.inl (h.other _ (by tauto) (by tauto) (by tauto))

end Septic.Ninety
