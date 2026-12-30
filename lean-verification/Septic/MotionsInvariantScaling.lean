import Septic.MotionsInvariantForms

/-! Записка 61. §6. Действие аффинной группы на однородных инвариантах над расширениями. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}

theorem scale_form {J : Type} {A : MvPolynomial J k} (h : A.IsHomogeneous D)
    (z : J → M) (c : M) :
    aeval (fun l => c*z l) A = c^D * aeval z A := by
  rw [← A.support_sum_monomial_coeff,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  have he : d.degree = D := by
    by_contra hn
    exact (mem_support_iff.mp hd) (h.coeff_eq_zero hn)
  simp only [aeval_monomial,Finsupp.prod,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [← he]
  unfold Finsupp.degree
  ac_rfl

theorem OrbitFixed.eval (hp : OrbitFixed G i P) (x : Fin n → M) (g : G) :
    aeval (fun l => x (g.val l) - x (g.val i)) P = aeval x P := by
  have he := congrArg (aeval x) (hp g)
  unfold basedPull at he
  rw [comp_aeval_apply] at he
  simpa only [map_sub,aeval_X] using he

theorem OrbitFixed.invariant (hp : OrbitFixed G i P) (x : Fin n → M) (g : G) :
    aeval (x ∘ g.val) P = aeval x P := by
  rw [← hp.eval (x ∘ g.val) 1]
  exact hp.eval x g

theorem OrbitFixed.affine (hp : OrbitFixed G i P) (hd : P.IsHomogeneous D)
    (x : Fin n → M) (c b : M) :
    aeval (fun l => c*x l+b) P = c^D * aeval x P := by
  rw [← hp.eval (fun l => c*x l+b) 1,← hp.eval x 1]
  simp only [add_sub_add_right_eq_sub,← mul_sub]
  exact scale_form hd _ c

theorem FullSystem.affine (h : FullSystem G i D T) (x : Fin n → M) (c b : M) (p : T) :
    orbitValues T (fun l => c*x l+b) p = c^D * orbitValues T x p :=
  (h.1 p.property).1.affine (h.1 p.property).2 x c b

theorem FullSystem.invariant (h : FullSystem G i D T) (x : Fin n → M) (g : G) (p : T) :
    orbitValues T (x ∘ g.val) p = orbitValues T x p :=
  (h.1 p.property).1.invariant x g

end Septic.Motions
