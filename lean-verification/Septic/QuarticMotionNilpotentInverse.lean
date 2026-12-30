import Septic.QuarticMotionNewton

/-! Записка 62. §6. Формальная обратимость на точках со значениями в кольцах с нильпотентным идеалом. -/
namespace Septic.QuarticMotion
open Matrix Finset
open scoped Classical
variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
    {J : Ideal A} {a x y z : I → A} {L : Matrix I I A} {F : (I → A) → I → A}

theorem FirstApprox.unique_mod (h : FirstApprox J a F L) (hl : IsUnit L)
    (hx : inside J (x-a)) (hz : inside J (z-a)) (he : F x = F z) (n : ℕ) :
    inside (J^(n+1)) (x-z) := by
  induction n with
  | zero =>
    rw [zero_add,pow_one,← sub_sub_sub_cancel_right x z a]
    exact hx.sub hz
  | succ n ih =>
    obtain ⟨U,rfl⟩ := hl
    have hu := h x z n hx hz ih
    rw [he,sub_self] at hu
    have ht := ((inside.zero _).sub hu).apply_matrix (↑(U⁻¹) : Matrix I I A)
    rw [zero_sub,zero_sub,neg_neg,mulVec_mulVec,Units.inv_mul,one_mulVec] at ht
    exact ht

theorem FirstApprox.inverse (h : FirstApprox J a F L) (hl : IsUnit L)
    (hj : IsNilpotent J) (hy : inside J (F a-y)) :
    ∃! x, inside J (x-a) ∧ F x = y := by
  obtain ⟨n,hn⟩ := hj
  have hh (x z : I → A) (he : inside (J^(n+1)) (x-z)) : x = z := by
    funext i
    have hi := he i
    rw [pow_succ,hn,zero_mul,Pi.sub_apply] at hi
    exact sub_eq_zero.mp hi
  obtain ⟨x,hx,he⟩ := h.solve_mod hl hy n
  have hf := hh _ _ he
  refine ⟨x,⟨hx,hf⟩,?_⟩
  rintro z ⟨hz,hg⟩
  exact hh _ _ (h.unique_mod hl hz hx (hg.trans hf.symm) n)

end Septic.QuarticMotion
