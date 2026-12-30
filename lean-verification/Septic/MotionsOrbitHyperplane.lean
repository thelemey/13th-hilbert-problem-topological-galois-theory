import Septic.MotionsOrbitBase

/-! Записка 61. §6. Ограничение орбитального произведения на гиперплоскость и выделение одного множителя. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]

noncomputable def vanishingTest (i j : Fin n) (x v : Fin n → M) (l : Fin n) :=
  (x j-x i)*v l - testForm i x v * (Pi.single j 1 : Fin n → M) l

theorem vanishing_eval (i j : Fin n) (x y v : Fin n → M) :
    testForm i y (vanishingTest i j x v) =
      (x j-x i)*testForm i y v - testForm i x v*(y j-y i) := by
  conv_rhs => rhs; rhs; rw [← test_single i j y]
  simp only [vanishingTest,testForm,sub_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem orbit_vanish (G : Subgroup (Equiv.Perm (Fin n))) (i j : Fin n)
    (x v : Fin n → M) : orbitForm G i x (vanishingTest i j x v) = 0 := by
  apply prod_eq_zero (mem_univ (1:G))
  change testForm i x _ = 0
  rw [vanishing_eval,mul_comm,sub_self]

theorem common_factor [Infinite M]
    (h : ∀ v, orbitForm G i x v = 0 → orbitForm G i y v = 0) (j : Fin n) :
    ∃ g : G, ∀ l, (x j-x i)*(y (g.val l)-y (g.val i)) =
      (x l-x i)*(y (g.val j)-y (g.val i)) := by
  let L (g : G) : MvPolynomial (Fin n) M :=
    C (x j-x i) * testPolynomial i (y ∘ g.val) -
    testPolynomial i x * C (y (g.val j)-y (g.val i))
  have he (v : Fin n → M) (g : G) :
      eval v (L g) = testForm i (y ∘ g.val) (vanishingTest i j x v) := by
    simp only [L,map_sub,map_mul,eval_C,eval_test,vanishing_eval,Function.comp_apply]
  have hp : ∏ g : G, L g = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_prod,map_zero]
    simp only [he]
    exact h _ (orbit_vanish G i j x v)
  obtain ⟨g,_,hg⟩ := prod_eq_zero_iff.mp hp
  refine ⟨g,fun l => ?_⟩
  have hh := he (Pi.single l 1) g
  rw [hg,map_zero,vanishing_eval,test_single,test_single] at hh
  exact sub_eq_zero.mp hh.symm

end Septic.Motions
