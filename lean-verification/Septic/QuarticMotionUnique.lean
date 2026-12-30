import Septic.QuarticMotionLemmaFour
import Septic.QuarticMotionFlat

/-! Записка 62. §4. Единственность в монической нормировке с нулевым свободным членом. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

omit hf hx hd hy hs [CharZero M] [IsAlgClosed k] in
theorem affine_quartic {u' v' w' r t : M}
    (h : quartic u' v' w' = C r * quartic u v w + C t) : u' = u ∧ v' = v ∧ w' = w := by
  have hh := congrArg (eval 0) h
  rw [eval_add,eval_mul,eval_C,eval_C,quartic_zero,quartic_zero,mul_zero,zero_add] at hh
  subst t
  rw [map_zero,add_zero] at h
  have hr := congrArg (fun P : M[X] => P.coeff 4) h
  simp only [quartic_top,coeff_C_mul,mul_one] at hr
  subst r
  rw [map_one,one_mul] at h
  have he (i : Fin 4) : ![1,u',v',w'] i = ![1,u,v,w] i :=
    (poly_coef _ i).symm.trans ((congrArg (fun P : M[X] => P.coeff (4-i.val)) h).trans
      (poly_coef _ i))
  exact ⟨he 1,he 2,he 3⟩

theorem second_quartic {u' v' w' : M} :
    Second D x (quartic u' v' w') ↔ u' = u ∧ v' = v ∧ w' = w := by
  constructor
  · intro h
    obtain ⟨r,t,he⟩ := (second_kernel hf hx hd hy hs).mp h
    let y := values x (quartic u v w)
    let c := r * (y 1 - y 0)⁻¹
    apply affine_quartic (r:=c) (t:=t - c * y 0)
    rw [he,Motions.normalize,map_sub,map_mul]
    unfold c y
    rw [map_mul]
    ring
  rintro ⟨rfl,rfl,rfl⟩
  exact (flat_of_ratios (hy.ne (by decide : (1:Label) ≠ 0)) hs).second (quartic_degree ..).le

theorem unique_quartic {u' v' w' : M} (h : Flat D (values x (quartic u' v' w'))) :
    u' = u ∧ v' = v ∧ w' = w :=
  (second_quartic hf hx hd hy hs).mp (h.second (quartic_degree ..).le)

end Septic.QuarticMotion
