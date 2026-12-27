import Septic.PoleProjection

/-! Записка 43, §4. Сначала исключаем второй полюс над D(p),
затем первый над D. Четвёртый столбец b произволен. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {D : IntermediateField k M}

theorem distinct_from_pole (hp : Transcendental D p) {x : M} (hx : x ∈ D) : x - p ≠ 0 := by
  intro h
  have he : algebraMap D M (⟨x,hx⟩ : D) = p := sub_eq_zero.mp h
  rw [← he] at hp
  exact hp (isAlgebraic_algebraMap _)

theorem two_poles {t b : Label → M} (hi : Function.Injective t)
    (ht : ∀ i, t i ∈ D) (hb : ∀ i, b i ∈ D)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    {A C l U V W : M} (he : ∀ i,
      l*b i = U + V*t i + W*t i^2 + A*(t i-p)⁻¹ + C*(t i-q)⁻¹) :
    A = 0 ∧ C = 0 := by
  let e (i : Label) := (t i - p)⁻¹
  have mem {x : M} (h : x ∈ D) : x ∈ D⟮p⟯ := D⟮p⟯.algebraMap_mem (⟨x,h⟩ : D)
  have hem (i : Label) : e i ∈ D⟮p⟯ :=
    D⟮p⟯.inv_mem (D⟮p⟯.sub_mem (mem (ht i)) (mem_adjoin_simple_self D p))
  have hc : C = 0 := by
    apply pole_over_field D⟮p⟯ hi (fun i => mem (ht i)) (fun i => mem (hb i)) hem hq
      (B := l) (C := -A) (U := -U) (V := -V) (W := -W)
    intro i
    unfold e
    linear_combination -(he i)
  refine ⟨?_,hc⟩
  apply pole_over_field D hi ht hb ht hp (B := l) (C := 0) (U := -U) (V := -V) (W := -W)
  intro i
  rw [hc] at he
  linear_combination -(he i)

end Septic
