import Septic.SynchronizedPoints

/-! Записка 49, §6. Если удвоение сохраняет непостоянство,
достаточно одной точки порядка два для всех целых множителей.
Нечётный множитель проверяется переносом на эту точку. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter IntermediateField
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W : WeierstrassCurve F} {P C : (W.baseChange M).toAffine.Point}

theorem moves_add (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : Moves F P) (hc : ¬ Moves F C) : Moves F (P+C) := by
  by_contra hn
  refine not_moves_of_fixed hd (P := P) (fun σ => ?_) hp
  have he := fixes hf hn σ
  rwa [map_add,fixes hf hc σ,add_left_inj] at he

theorem moves_odd (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : Moves F P) (hc : ¬ Moves F C) (hn : C ≠ 0) (h2 : C+C = 0) (m : ℕ) :
    Moves F ((2*m+1) • P) := by
  obtain ⟨σ,hσ⟩ := point_conjugacy hd hp (moves_add hd hf hp hc)
  by_contra he
  have hh := fixes hf he σ
  rw [map_nsmul,hσ,smul_add,add_eq_left] at hh
  rw [add_smul,one_smul,mul_comm,mul_smul,two_smul,h2,smul_zero,zero_add] at hh
  exact hn hh

omit [IsAlgClosed M] in
theorem not_moves_zero (F : Type) [Field F] [Algebra F M] (V : WeierstrassCurve M) :
    ¬ Moves F (0 : V.toAffine.Point) := by
  rintro ⟨x,hx,_⟩
  contradiction

theorem moves_multiple (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hdouble : ∀ R : (W.baseChange M).toAffine.Point, Moves F R → Moves F (R+R))
    (hn : C ≠ 0) (h2 : C+C = 0) (hp : Moves F P) {n : ℕ} (h : n ≠ 0) :
    Moves F (n • P) := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases he : n%2 = 0
    · have hh := ih (n/2) (by omega) (hdouble P hp) (by omega)
      rw [← two_smul ℕ P,← mul_smul,show n/2*2 = n by omega] at hh
      exact hh
    · have hc : ¬ Moves F C := by
        intro hC
        have hh := hdouble C hC
        rw [h2] at hh
        exact not_moves_zero _ _ hh
      rw [show n = 2*(n/2)+1 by omega]
      exact moves_odd hd hf hp hc hn h2 _

theorem moves_integer (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hdouble : ∀ R : (W.baseChange M).toAffine.Point, Moves F R → Moves F (R+R))
    (hn : C ≠ 0) (h2 : C+C = 0) (hp : Moves F P) {n : ℤ} (h : n ≠ 0) :
    Moves F (n • P) := by
  have hm := moves_multiple hd hf hdouble hn h2 hp (Int.natAbs_ne_zero.mpr h)
  rcases le_total 0 n with h' | h'
  · rwa [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg h'] at hm
  · rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos h',neg_smul] at hm
    simpa only [Moves,axis_neg] using hm

end Septic.Cubic
