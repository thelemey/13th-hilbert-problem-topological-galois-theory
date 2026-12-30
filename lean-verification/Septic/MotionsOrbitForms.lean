import Septic.MotionsNormalize
import Mathlib.Algebra.MvPolynomial.Funext

/-! Записка 61. §6. Инвариантные однородные формы на пространстве конфигураций по модулю переноса. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}

def Varies (x : Fin n → M) : Prop := ∃ i j, x j ≠ x i

omit [Field M] in
theorem Varies.move (h : Varies x) (g : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j, x (g j) ≠ x (g i) := by
  by_contra! hh
  have he (j) : x j = x (g i) := by simpa using hh (g.symm j)
  obtain ⟨a,b,hn⟩ := h
  exact hn ((he b).trans (he a).symm)

noncomputable def testForm (i : Fin n) (x v : Fin n → M) : M :=
  ∑ l, v l * (x l - x i)

noncomputable def orbitForm (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (x v : Fin n → M) : M := ∏ g : G, testForm i (x ∘ g.val) v

theorem test_affine (i : Fin n) (x v : Fin n → M) (a b : M) :
    testForm i (fun l => a*x l+b) v = a * testForm i x v := by
  simp only [testForm,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem orbit_affine (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (x v : Fin n → M)
    (a b : M) : orbitForm G i (fun l => a*x l+b) v =
      a ^ Fintype.card G * orbitForm G i x v := by
  have he (g : G) : testForm i ((fun l => a*x l+b) ∘ g.val) v =
      a * testForm i (x ∘ g.val) v := test_affine i (x ∘ g.val) v a b
  simp only [orbitForm,he,prod_mul_distrib,prod_const,card_univ]

theorem orbit_invariant (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (x v : Fin n → M)
    (g : G) : orbitForm G i (x ∘ g.val) v = orbitForm G i x v :=
  Equiv.prod_comp (Equiv.mulLeft g) (fun u : G => testForm i (x ∘ u.val) v)

theorem orbit_map {N : Type} [Field N] (f : M →+* N)
    (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (x v : Fin n → M) :
    f (orbitForm G i x v) = orbitForm G i (f ∘ x) (f ∘ v) := by
  simp only [orbitForm,testForm,map_prod,map_sum,map_mul,map_sub,Function.comp_apply]

end Septic.Motions
