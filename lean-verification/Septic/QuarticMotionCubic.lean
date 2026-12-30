import Septic.QuarticMotionSplitting
import Septic.QuarticMotionPolynomial

/-! Записка 62. §5. Интерполяция кубического изменения коэффициентов на четырёх блоках. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}
open Polynomial
variable {U W Z : M} {f : M → M} {p : Fin 3 → M}

noncomputable def cubic (p : Fin 3 → M) (z : M) := p 0*z^3 + p 1*z^2 + p 2*z

theorem cubic_constant (hc : (univ.image q).card = 4) (h : ∀ i, cubic p (q i) = U) :
    p = 0 ∧ U = 0 := by
  let Q := poly ![0,p 0,p 1,p 2]
  have he (z : M) : eval z Q = cubic p z := by simp [Q,poly,cubic]
  have hn : Q.natDegree = 0 := by
    by_contra ht
    have hh := bound_card (P:=Q) (x:=q) (w:=U) (fun i => (he _).trans (h i))
      (Nat.pos_of_ne_zero ht)
    have hd : Q.natDegree ≤ 3 := by
      unfold Q poly
      simp only [Matrix.cons_val_zero,map_zero,zero_mul,zero_add]
      compute_degree!
    omega
  have hp : p = 0 := by
    funext j
    have hh := poly_coef ![0,p 0,p 1,p 2] (j.succ)
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 4-j.succ.val by rw [hn];omega)] at hh
    fin_cases j <;> exact hh.symm
  exact ⟨hp,by simpa [hp,cubic] using (h 0).symm⟩

noncomputable def cubicValues (q : Label → M) :
    ((Fin 3 → M) × M) →ₗ[M] (Blocks q → M) where
  toFun p t := cubic p.1 t.val + p.2
  map_add' x y := by ext t;simp [cubic];ring
  map_smul' a x := by ext t;simp [cubic];ring

theorem cubic_bijective (hc : (univ.image q).card = 4) : Function.Bijective (cubicValues q) := by
  have hi : Function.Injective (cubicValues q) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨p,a⟩ h
    have he (i : Label) : cubic p (q i) + a = 0 := congrFun h (block q i)
    obtain ⟨rfl,hh⟩ := cubic_constant hc (fun i => eq_neg_of_add_eq_zero_left (he i))
    rw [neg_eq_zero.mp hh]
    rfl
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [finrank_prod,finrank_pi,finrank_self,finrank_pi,block_card hc,Fintype.card_fin]

end Septic.QuarticMotion
