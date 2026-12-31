import Septic.CurveIndexJetSum

/-! Записка 04. §7, лемма 4. На выделенной орбите при усреднении остаётся один первый джет. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}

theorem jet_collapse (R : G →* Matrix I I k) (v : I → G → k)
    (h : ∀ l g, g ≠ 1 → v l g = 0) (j : I) :
    (∑ l, ∑ g, v l g * R g⁻¹ l j) = v j 1 := by
  have he (l) : ∑ g, v l g * R g⁻¹ l j = v l 1 * R (1 : G)⁻¹ l j := by
    refine sum_eq_single_of_mem 1 (mem_univ _) ?_
    intro g _ hg
    rw [h l g hg,zero_mul]
  simp [he,Matrix.one_apply]

theorem jet_sum_value (R : G →* Matrix I I k)
    (h : ∀ g, g ≠ 1 → ∀ i, eval (x ∘ π g) (p i) = 0) (j : I) :
    eval x (jetSum π R p j) = eval x (p j) := by
  simp only [jetSum,map_sum,map_mul,eval_C,eval_rename]
  rw [jet_collapse R (fun l g => eval (x ∘ π g) (p l)) (fun l g hg => h g hg l) j,map_one]
  rfl

theorem jet_sum_deriv (R : G →* Matrix I I k)
    (h : ∀ g, g ≠ 1 → ∀ i l, eval (x ∘ π g) (pderiv l (p i)) = 0) (j : I) (b : J) :
    eval x (pderiv b (jetSum π R p j)) = eval x (pderiv b (p j)) := by
  have he (l g) (hg : g ≠ 1) : eval x (pderiv b (rename (π g) (p l))) = 0 := by
    obtain ⟨i,rfl⟩ := (π g).surjective b
    rw [pderiv_rename (π g).injective,eval_rename]
    exact h g hg l i
  simp only [jetSum,map_sum,pderiv_mul,pderiv_C,mul_zero,add_zero,map_mul,eval_C]
  rw [jet_collapse R (fun l g => eval x (pderiv b (rename (π g) (p l)))) he j,map_one]
  change eval x (pderiv b (rename id (p j))) = _
  rw [rename_id]
  rfl

end Septic.CurveIndex
