import Septic.TangentHalf

/-! Записка 49, §7. На короткой кубике не более четырёх
точек, зануляемых умножением на два, включая нуль. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine Quarter
open scoped Classical
variable {M : Type} [Field M] [CharZero M] {W : WeierstrassCurve M}

theorem two_subset (ha : W.a₁ = 0) (hb : W.a₃ = 0)
    {x y : M} (h : W.toAffine.Nonsingular x y)
    (ht : Point.some h + Point.some h = 0) : y = 0 ∧ cubicRhs W x = 0 := by
  have he := eq_neg_of_add_eq_zero_left ht
  rw [Point.neg_some,Point.some.injEq] at he
  have hy : y = 0 := by
    have hh := he.2
    simp only [negY,toAffine,ha,hb] at hh
    apply (mul_eq_zero.mp _).resolve_left (show (2:M) ≠ 0 by norm_num)
    linear_combination hh
  exact ⟨hy,by rw [← (on_iff ha hb).mp h.1,hy]; ring⟩

theorem two_count (ha : W.a₁ = 0) (hb : W.a₃ = 0) :
    Finite {P : W.toAffine.Point // P+P = 0} ∧ Nat.card {P : W.toAffine.Point // P+P = 0} ≤ 4 := by
  let f : M[X] := X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆
  have hn : f.natDegree = 3 := by unfold f; compute_degree!
  have hf : f ≠ 0 := by intro hz; simp [hz] at hn
  let S := f.roots.toFinset
  let T := {P : W.toAffine.Point // P+P = 0}
  have hh (P : T) : ∃ t : Option S, t.map Subtype.val = axis P.val := by
    obtain ⟨P,hP⟩ := P
    cases P with
    | zero => exact ⟨none,rfl⟩
    | @some x y h =>
      have he := (two_subset ha hb h hP).2
      have hx : x ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hf).mpr
        (by simpa [f,IsRoot,cubicRhs] using he))
      exact ⟨some ⟨x,hx⟩,rfl⟩
  choose φ hφ using hh
  have hi : Function.Injective φ := by
    intro P Q he
    have hu := (hφ P).symm.trans ((congrArg (Option.map Subtype.val) he).trans (hφ Q))
    apply Subtype.ext
    rcases (axis_fiber _ _).mp hu with h|h
    · exact h
    · exact h.trans (eq_neg_of_add_eq_zero_left Q.property).symm
  have hs : S.card ≤ 3 := by
    rw [← hn]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hc := Nat.card_le_card_of_injective φ hi
  rw [Nat.card_eq_fintype_card (α := Option S),Fintype.card_option,Fintype.card_coe] at hc
  exact ⟨Finite.of_injective φ hi,hc.trans (Nat.succ_le_succ hs)⟩

end Septic.Cubic
