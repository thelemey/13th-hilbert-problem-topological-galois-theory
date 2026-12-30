import Septic.MotionsOrbitForms

/-! Записка 61. §6. Отсутствие базисных точек над любым расширением бесконечного поля. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]

noncomputable def testPolynomial (i : Fin n) (x : Fin n → M) : MvPolynomial (Fin n) M :=
  ∑ l, X l * C (x l - x i)

theorem eval_test (i : Fin n) (x v : Fin n → M) :
    eval v (testPolynomial i x) = testForm i x v := by
  simp [testPolynomial,testForm]

noncomputable def orbitDual (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (x : Fin n → M) : MvPolynomial (Fin n) M :=
  ∏ g : G, testPolynomial i (x ∘ g.val)

theorem eval_orbit_dual (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (x v : Fin n → M) : eval v (orbitDual G i x) = orbitForm G i x v := by
  simp only [orbitDual,map_prod,eval_test,orbitForm]

theorem test_single (i j : Fin n) (x : Fin n → M) :
    testForm i x (Pi.single j 1) = x j - x i := by
  simp [testForm,Pi.single_apply,ite_mul]

theorem Varies.orbit_ne (h : Varies x) (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    orbitDual G i x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro g _
  obtain ⟨j,hj⟩ := h.move g.val i
  intro he
  have hh := congrArg (eval (Pi.single j 1)) he
  rw [eval_test,test_single,map_zero] at hh
  exact hj (sub_eq_zero.mp hh)

theorem Varies.base_free (k : Type) [Field k] [Infinite k] [Algebra k M]
    (h : Varies x) (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    ∃ v : Fin n → k, orbitForm G i x (algebraMap k M ∘ v) ≠ 0 := by
  by_contra! hn
  apply h.orbit_ne G i
  apply MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective (algebraMap k M).injective)
  intro w hw
  obtain ⟨v,rfl⟩ := Set.range_piMap _ ▸ hw
  rw [map_zero,eval_orbit_dual]
  exact hn v

end Septic.Motions
