import Septic.DoubleSpecial
import Septic.HamiltonMotion

/-! Записка 46. Особая семёрка имеет только одну кратную точку,
и эта точка ровно двойная. Гамильтонова матрица не может выродиться. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

variable [CharZero M]

theorem exceptional_no_cube (z : M) (P : M[X]) :
    exceptionalSeven M ≠ (X-C z)^3*P := by
  intro he
  have hh : z = 1 := by
    apply exceptional_bezout
    · rw [he,hessian7]
      simp [derivative_mul,derivative_pow]
    · rw [he,hessian7]
      simp [derivative_mul,derivative_pow]
  subst z
  have hz : eval (1:M) (derivative (derivative (exceptionalSeven M))) = 0 := by
    rw [he]
    simp [derivative_mul,derivative_pow]
  norm_num [exceptionalSeven,derivative_mul,derivative_pow] at hz

omit [CharZero M] in
theorem triple_factor (x : Label → M) {u : M} (h₁ : i ≠ j) (h₂ : i ≠ l) (h₃ : j ≠ l)
    (hi : x i = u) (hj : x j = u) (hl : x l = u) :
    ∃ P, sevenPolynomial x = (X-C u)^3*P := by
  let S := (univ : Finset Label).erase i
  have hj' : j ∈ S := mem_erase.mpr ⟨h₁.symm,mem_univ _⟩
  have hl' : l ∈ S.erase j := mem_erase.mpr ⟨h₃.symm,mem_erase.mpr ⟨h₂.symm,mem_univ _⟩⟩
  refine ⟨pointsPolynomial ((S.erase j).erase l) x,?_⟩
  rw [sevenPolynomial,pointsPolynomial,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ hj',← mul_prod_erase _ _ hl',hi,hj,hl,pointsPolynomial]
  ring

theorem exceptional_regular (ht : sevenPolynomial t = exceptionalSeven M)
    (hx : Hamilton x) (hn : ∃ i, x i ≠ 0) : ¬ WeakPair t x := by
  intro h
  rcases h.dichotomy with h|⟨p,q,hp⟩
  · exact exceptional_not_hamiltonian ht (h.hamiltonian hx)
  obtain ⟨a,b,ha,_,hb,_,hab⟩ := hx.avoid_two hn q q
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,l,m,hj,hl,hlj,hm,hmj,hml⟩ := hx.four hi
  have he : ∃ c, x c ≠ q ∧ x c ≠ x a ∧ x c ≠ x b := by
    by_contra! h
    have hu (z) : x z = q ∨ x z = x a ∨ x z = x b :=
      or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ => h z h₁ h₂
    have h₁ := hu i
    have h₂ := hu j
    have h₃ := hu l
    have h₄ := hu m
    grind
  obtain ⟨c,hc,hca,hcb⟩ := he
  obtain ⟨P,hP⟩ := triple_factor t (ne_of_apply_ne x hab) (ne_of_apply_ne x hca.symm)
    (ne_of_apply_ne x hcb.symm) ((hp a).resolve_right ha) ((hp b).resolve_right hb)
    ((hp c).resolve_right hc)
  exact exceptional_no_cube p P (ht.symm.trans hP)

end Septic
