import Septic.CostPlaneReduce

/-! Записка 60. §4. Специализация произвольной матрицы и существование точек общего сечения. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

theorem specialize_finite {k I : Type} [Field k] [Fintype I] [Algebra k M] {x : I → M}
    (hi : AlgebraicIndependent k x) (c : I → k) :
    ∃ (V : ValuationSubring M) (j : k →+* Resid V),
      (∀ a, Reduces V (algebraMap k M a) (j a)) ∧ ∀ l, Reduces V (x l) (j (c l)) := by
  let f := Fintype.equivFin I
  obtain ⟨V,j,hj,h⟩ := specialize (hi.comp f.symm f.symm.injective) (c ∘ f.symm)
  exact ⟨V,j,hj,fun i => by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h (f i)⟩

theorem plane_place {k : Type} [Field k] [CharZero k] [Algebra k M]
    (hi : AlgebraicIndependent k A) (e : Fin m ⊕ Fin r ≃ Fin n) :
    ∃ V : ValuationSubring M, CharZero (Resid V) ∧
      ∀ p, Reduces V (A p) (specialPlane (Resid V) e p) := by
  obtain ⟨V,j,_,hj⟩ := specialize_finite hi (specialPlane k e)
  have hz : CharZero (Resid V) := by
    constructor
    intro a b hab
    apply Nat.cast_injective (R:=k)
    apply j.injective
    simpa only [map_natCast] using hab
  exact ⟨V,hz,fun p => by simpa [specialPlane,apply_ite j] using hj p⟩

open MvPolynomial in
theorem plane_zero [IsAlgClosed M] (A : Fin n × Fin (m+1) → M) :
    ∃ t, t ≠ 0 ∧ Moments m (plane A t) := by
  let p (j : Fin m) : MvPolynomial (Fin (m+1)) M :=
    ∑ i : Fin n, (∑ l : Fin (m+1), C (A (i,l)) * X l) ^ (j.val+1)
  have he (t : Fin (m+1) → M) (j : Fin m) :
      aeval t (p j) = ∑ i, plane A t i ^ (j.val+1) := by
    simp only [p,plane,map_sum,map_pow,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply]
  have hz (j : Fin m) : aeval (0 : Fin (m+1) → M) (p j) = 0 := by
    rw [he]; simp [plane]
  obtain ⟨t,hn,ht⟩ := common_zero p hz (by omega)
  exact ⟨t,hn,fun j => (he t j).symm.trans (ht j)⟩

theorem plane_sol_exists [IsAlgClosed M] [CharZero (Resid V)]
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) :
    ∃ t, PlaneSol A t := by
  obtain ⟨t,ht,hm⟩ := plane_zero A
  have hn := (plane_affine_reduce hA ht hm).1
  exact ⟨_,inv_mul_cancel₀ hn,plane_moments hm (t 0)⁻¹⟩

theorem plane_injective [CharZero (Resid V)]
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) (hr : 0 < r) :
    Function.Injective (plane A) := by
  intro s t h
  by_contra hn
  have hd : ∃ j, s j - t j ≠ 0 := by simpa [sub_eq_zero,funext_iff] using hn
  obtain ⟨c,b,_,hb,i,hi⟩ := integral_coordinates V (fun j => s j - t j) hd
  have hz (a) : b (pivot e a) = 0 := by
    have hh := plane_reduce hA hb a
    rw [plane_scale,plane_sub,h,sub_self,mul_zero,special_plane] at hh
    exact hh.unique (Reduces.zero V)
  apply hi
  cases i using Fin.cases with
  | zero => simpa [pivot] using hz (e (.inr ⟨0,hr⟩))
  | succ a => simpa [pivot] using hz (e (.inl a))

end Septic.Cost
