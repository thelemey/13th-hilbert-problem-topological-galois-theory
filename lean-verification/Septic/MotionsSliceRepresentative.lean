import Septic.MotionsPinnedRows

/-! Записка 61. §6. Выбор единственного представителя по модулю 1 и X, зануляющего обе опорные скорости. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}
variable {i j : Fin n} {W : Type} [AddCommGroup W] [Module M W]

theorem correct_affine (hj : x j ≠ x i) (v : Fin n → M) :
    ∃! q : M × M, v i = q.1*x i + q.2 ∧ v j = q.1*x j + q.2 := by
  let a := (v j-v i)/(x j-x i)
  have he : a*(x j-x i) = v j-v i := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
  refine ⟨(a,v i-a*x i),⟨by dsimp;ring,by dsimp;linear_combination -he⟩,?_⟩
  rintro ⟨b,c⟩ ⟨hu,hv⟩
  change v i = b*x i+c at hu
  change v j = b*x j+c at hv
  have hb : b = a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hj)
    rw [he,hu,hv]
    ring
  exact Prod.ext hb (show c = v i-a*x i by rw [hu,hb];ring)

theorem slice_representative (hj : x j ≠ x i) (hd : 0 < d) (v : Variations k M d) :
    ∃! w : Variations k M d,
      w ∈ LinearMap.ker ((anchors M i j).comp (tangent k x d)) ∧ w.1 = v.1 ∧
      (∃ a b, w.2.val = v.2.val - (C a * X + C b)) ∧
      chartDifferential x i j (tangent k x d w) = chartDifferential x i j (tangent k x d v) := by
  let t := tangent k x d
  obtain ⟨q,⟨hi,hj'⟩,hu⟩ := correct_affine hj (t v)
  have ha (a b : M) : C a * X + C b ∈ degreeLT M (d+1) := by
    apply mem_degreeLT.mpr
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Nat.cast_lt]
    have hh := natDegree_add_le (C a * X) (C b)
    have h := natDegree_mul_le (p:=C a) (q:=X)
    rw [natDegree_C,natDegree_X] at h
    rw [natDegree_C] at hh
    omega
  let w : Variations k M d := (v.1,⟨_,sub_mem v.2.property (ha q.1 q.2)⟩)
  have he {u : Variations k M d} {a b : M} (h : u.1 = v.1)
      (hp : u.2.val = v.2.val - (C a * X + C b)) (l : Fin n) :
      t u l = t v l - (a*x l + b) := by
    change u.1 _ + eval _ u.2.val = v.1 _ + eval _ v.2.val - _
    rw [h,hp,eval_sub,eval_add,eval_mul,eval_C,eval_C,eval_X];ring
  have hw (l : Fin n) : t w l = t v l - (q.1*x l + q.2) := he (u:=w) (a:=q.1) (b:=q.2) rfl rfl l
  refine ⟨w,⟨?_,rfl,⟨q.1,q.2,rfl⟩,?_⟩,?_⟩
  · change (t w i,t w j) = (0,0)
    rw [hw,hw,hi,hj',sub_self,sub_self]
  · suffices hh : chartDifferential x i j (t v-t w) = 0 by
      exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans hh)).symm
    apply (chart_kernel hj _).mpr
    exact ⟨q.1,q.2,fun l => by rw [Pi.sub_apply,hw,sub_sub_cancel]⟩
  rintro u ⟨hs,h,⟨a,b,hp⟩,_⟩
  change (t u i,t u j) = (0,0) at hs
  rw [he h hp,he h hp] at hs
  have hh : (a,b) = q := hu (a,b) ⟨sub_eq_zero.mp (Prod.mk.inj hs).1,
    sub_eq_zero.mp (Prod.mk.inj hs).2⟩
  apply Prod.ext
  · exact h
  apply Subtype.ext
  change u.2.val = v.2.val - (C q.1 * X + C q.2)
  rw [← hh]
  exact hp

end Septic.Motions
