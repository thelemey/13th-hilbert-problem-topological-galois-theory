import Septic.Theta

/-! Записка 41, §9. Возведение в квадрат сохраняет семь различных
сопряжённых и меняет обычную форму на явный множитель. -/
namespace Septic
open Polynomial
open scoped KaehlerDifferential

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k M] [Algebra E M]
    {y : Label → M}

theorem square_injective (r : Realizes E y) (hi : Function.Injective y) :
    Function.Injective (fun i => y i ^ 2) := by
  intro i j h
  apply separates r hi (P := X^2) (by simp) (by simp)
  change aeval (y i) (X^2 : E[X]) = aeval (y j) (X^2 : E[X])
  rw [map_pow,map_pow,aeval_X,aeval_X]
  exact h

theorem PermutesSeven.square (ρ : A7 ≃* (M ≃ₐ[E] M)) (hy : PermutesSeven ρ y) :
    PermutesSeven ρ (fun i => y i ^ 2) := by
  intro g i
  rw [map_pow,hy g i]

theorem sum_ne_zero (r : Realizes E y) (hi : Function.Injective y)
    {i j : Label} (hne : i ≠ j) : y i + y j ≠ 0 := by
  intro he
  apply (square_injective r hi).ne hne
  simp only [eq_neg_of_add_eq_zero_left he,neg_sq]

theorem wedge_square (k : Type) [Field k] [Algebra k M] (v : Fin 3 → M) :
    wedge k (fun i => v i ^ 2) = (8*v 0*v 1*v 2) • wedge k v := by
  let d := KaehlerDifferential.D k M
  let L := (exteriorPower.ιMulti M 3 (M := Ω[M⁄k])).toMultilinearMap
  have he : d ∘ (fun i => v i ^ 2) = fun i => (2*v i) • (d ∘ v) i := by
    funext j
    rw [Function.comp_apply,Function.comp_apply,pow_two,d.leibniz,two_mul,add_smul]
  have hp : (∏ i, (2*v i)) = 8*v 0*v 1*v 2 := by rw [Fin.prod_univ_three]; ring
  have hh := L.map_smul_univ (fun i => 2*v i) (d ∘ v)
  rw [hp,← he] at hh
  exact hh

end Septic
