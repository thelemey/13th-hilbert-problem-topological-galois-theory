import Mathlib.Algebra.CharZero.Infinite
import Septic.CostTwistFamily
import Mathlib.Algebra.MvPolynomial.Funext

/-! Записка 60. §4. Плотность плоскостей семейства и их стандартные редукции для любого выбора строк. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {V : ValuationSubring M}

variable [CharZero k]

open MvPolynomial in
theorem family_dense (hi : AlgebraicIndependent k x) (h : m+1 ≤ n)
    {P : MvPolynomial (Fin n × Fin (m+1)) M} (hP : P ≠ 0) :
    ∃ b : Fin n × Fin (m+1) → k, eval (planeFamily x h b) P ≠ 0 := by
  let f (u : Fin n × Fin (m+1)) (v : k) :=
    algebraMap k M (gridBasis k h u) + constantTerm x * algebraMap k M v
  have hf (u) : Function.Injective (f u) := fun _ _ he =>
    (algebraMap k M).injective (mul_left_cancel₀ (constant_term_ne hi) (add_left_cancel he))
  by_contra hn
  apply hP
  apply MvPolynomial.funext_set (fun u => Set.range (f u))
    (fun u => Set.infinite_range_of_injective (hf u))
  intro y hy
  have he (u) : ∃ v, f u v = y u := hy u (Set.mem_univ _)
  choose b hb using he
  rw [← show planeFamily x h b = y from funext hb,map_zero]
  exact Classical.byContradiction (fun hh => hn ⟨b,hh⟩)

theorem family_place (hi : AlgebraicIndependent k x) (e : Fin m ⊕ Fin r ≃ Fin n)
    (hr : 0 < r) (h : m+1 ≤ n) (b : Fin n × Fin (m+1) → k) :
    ∃ V : ValuationSubring M, CharZero (Resid V) ∧
      ∀ p, Reduces V (twisted x (planeFamily x h b) p) (specialPlane (Resid V) e p) := by
  obtain ⟨V,j,hc,hx⟩ := specialize hi (grid k e)
  have hz : CharZero (Resid V) := by
    constructor
    intro u v huv
    apply Nat.cast_injective (R:=k)
    apply j.injective
    simpa only [map_natCast] using huv
  refine ⟨V,hz,fun p => ?_⟩
  have he := Reduces.sum univ fun i : Fin n =>
    ((hx p.1).pow i.val).mul (family_reduce hc hx hr h b (i,p.2))
  have hs : j (twisted (grid k e) (gridBasis k h) p) = specialPlane (Resid V) e p := by
    rw [grid_basis]
    simp [specialPlane,apply_ite j]
  rw [← hs]
  simp only [twisted,map_sum,map_pow,map_mul]
  exact he

end Septic.Cost
