import Septic.MotionsOrbitSeparate
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Записка 61. §6. Линейная система однородных многочленов степени порядка группы над полем констант. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]

noncomputable def orbitSection (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (v : Fin n → k) :
    MvPolynomial (Fin n) k :=
  ∏ g : G, ∑ l, C (v l) * (X (g.val l) - X (g.val i))

theorem eval_orbit_section (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (v : Fin n → k) (x : Fin n → M) :
    aeval x (orbitSection G i v) = orbitForm G i x (algebraMap k M ∘ v) := by
  simp only [orbitSection,map_prod,map_sum,map_mul,map_sub,aeval_C,aeval_X,
    orbitForm,testForm,Function.comp_apply]

theorem orbit_homogeneous (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (v : Fin n → k) :
    IsHomogeneous (orbitSection G i v) (Fintype.card G) := by
  have he : Fintype.card G = ∑ _g : G, 1 := by simp
  rw [he]
  apply IsHomogeneous.prod
  intro g _
  apply IsHomogeneous.sum
  intro l _
  apply IsHomogeneous.C_mul
  exact (homogeneousSubmodule (Fin n) k 1).sub_mem (isHomogeneous_X _ _) (isHomogeneous_X _ _)

noncomputable def orbitSystem (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n)))
    (i : Fin n) : Submodule k (MvPolynomial (Fin n) k) :=
  Submodule.span k (Set.range (orbitSection (k:=k) G i))

theorem system_homogeneous (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    orbitSystem k G i ≤ homogeneousSubmodule (Fin n) k (Fintype.card G) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact orbit_homogeneous G i v

end Septic.Motions
