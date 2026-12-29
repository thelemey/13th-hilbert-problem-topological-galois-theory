import Septic.CubicSeven

/-! Записка 49, §6. Для разных точек идеалы взаимно просты.
В критерии суммы достаточно отдельных проверок зануления. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M}

theorem distinct_ideals {P R : W.toAffine.Point} (h : P ≠ R) :
    atPoint P ⊔ atPoint R = ⊤ := by
  cases P with
  | zero => simp [atPoint,Ideal.one_eq_top]
  | @some x y hp =>
    cases R with
    | zero => simp [atPoint,Ideal.one_eq_top]
    | @some w t hr =>
      let S := XYIdeal W.toAffine x (C y) ⊔ XYIdeal W.toAffine w (C t)
      change S = ⊤
      rw [ne_eq,Point.some.injEq] at h
      have ht (a : M) (ha : a ≠ 0) (hm : mk W.toAffine (C (C a)) ∈ S) : S = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hm ((((isUnit_iff_ne_zero.mpr ha).map C).map C).map _)
      by_cases he : x = w
      · apply ht (t-y) (sub_ne_zero.mpr (fun e => h ⟨he,e.symm⟩))
        have h₁ : YClass W.toAffine (C y) ∈ S := Ideal.mem_sup_left
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have h₂ : YClass W.toAffine (C t) ∈ S := Ideal.mem_sup_right
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        convert S.sub_mem h₁ h₂ using 1
        simp only [YClass,map_sub]
        ring
      · apply ht (w-x) (sub_ne_zero.mpr (Ne.symm he))
        have h₁ : XClass W.toAffine x ∈ S := Ideal.mem_sup_left
          (Ideal.subset_span (Set.mem_insert _ _))
        have h₂ : XClass W.toAffine w ∈ S := Ideal.mem_sup_right
          (Ideal.subset_span (Set.mem_insert _ _))
        convert S.sub_mem h₁ h₂ using 1
        simp only [XClass,map_sub]
        ring

theorem mem_product {ι : Type} (P : ι → W.toAffine.Point)
    (hi : Function.Injective P) {f : W.toAffine.CoordinateRing}
    (hm : ∀ i, f ∈ atPoint (P i)) (s : Finset ι) : f ∈ ∏ i ∈ s, atPoint (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i s hn ih =>
    have hc : atPoint (P i) ⊔ (∏ j ∈ s, atPoint (P j)) = ⊤ := by
      apply Ideal.sup_prod_eq_top
      intro j hj
      exact distinct_ideals (hi.ne (show i ≠ j from fun e => hn (e.symm ▸ hj)))
    rw [Finset.prod_insert hn,Ideal.mul_eq_inf_of_coprime hc]
    exact ⟨hm i,ih⟩

theorem seven_distinct (P : Label → W.toAffine.Point) (Q : W.toAffine.Point)
    (hi : Function.Injective P) (hp : ∀ i, P i ≠ 0) (hq : Q ≠ 0)
    (hs : ∀ i, P i ≠ -Q) {f : W.toAffine.CoordinateRing} (hf : f ≠ 0)
    (hm : ∀ i, f ∈ atPoint (P i)) (hn : f ∈ atPoint (-Q)^4) (hd : weight f ≤ 11) :
    ∑ i, P i = (4:ℕ) • Q := by
  refine (seven_four P Q hp hq hf ?_ hd).1
  rw [Ideal.mul_eq_inf_of_coprime (Ideal.sup_pow_eq_top
    (Ideal.prod_sup_eq_top (fun i _ => distinct_ideals (hs i))))]
  exact ⟨mem_product P hi hm _,hn⟩

end Septic.Cubic
