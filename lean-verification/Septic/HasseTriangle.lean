import Septic.HasseProjection
import Septic.FrobeniusMatrixCriterion

/-! Записка 55. §3. Для кососимметрической эквивариантной матрицы с нулевыми суммами строк хватает одной треугольной суммы. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}

variable [CharP M 17]

theorem triangle_transitive (hw : Frobenius.Balanced W)
    (he : ∀ g : A7, ∀ i j, ρ g.val (W i j) = W (g • i) (g • j))
    (h : W 0 1 + W 1 2 + W 2 0 = 0) (i j l : Label) :
    W i j + W j l + W l i = 0 := by
  by_cases hij : i = j
  · subst j
    rw [hw.diagonal (k:=M) i,zero_add,hw.skew i l,add_neg_cancel]
  by_cases hjl : j = l
  · subst l
    rw [hw.diagonal (k:=M) j,add_zero,hw.skew i j,add_neg_cancel]
  by_cases hil : i = l
  · subst l
    rw [hw.diagonal (k:=M) i,add_zero,hw.skew i j,add_neg_cancel]
  let a : Triple := ⟨![0,1,2],by
    intro x y
    fin_cases x <;> fin_cases y <;> decide⟩
  let b : Triple := ⟨![i,j,l],by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [hij,hjl,hil,Ne.symm hij,Ne.symm hjl,Ne.symm hil]⟩
  obtain ⟨g,hg⟩ := moveTriple a b
  have ha : g • (0:Label) = i := DFunLike.congr_fun hg 0
  have hb : g • (1:Label) = j := DFunLike.congr_fun hg 1
  have hc : g • (2:Label) = l := DFunLike.congr_fun hg 2
  have hz := congrArg (ρ g.val) h
  rwa [map_add,map_add,map_zero,he g,he g,he g,ha,hb,hc] at hz

theorem triangle_zero (hw : Frobenius.Balanced W)
    (he : ∀ g : A7, ∀ i j, ρ g.val (W i j) = W (g • i) (g • j))
    (h : W 0 1 + W 1 2 + W 2 0 = 0) : W = 0 := by
  funext i j
  have hz := sum_eq_zero (s:=univ) (fun l _ => triangle_transitive hw he h i j l)
  rw [sum_add_distrib,sum_add_distrib,hw.rows,hw.cols,add_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hz
  exact (mul_eq_zero.mp hz).resolve_left (seven_ne M)

end Septic.HasseWitt
