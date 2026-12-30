import Septic.CostInverseSum
import Septic.CommonZero
import Septic.IntegralCoordinates
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 60. §4. Линейное сечение на коэффициентах подстановки и теорема о высоте. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}

noncomputable def cut (t : Fin (m+1) → M) (a : M) : M := ∑ j, a ^ j.val * t j

theorem cut_zero (t : Fin (m+1) → M) : cut t 0 = t 0 := by
  simp [cut,Fin.sum_univ_succ]

theorem cut_scale (t : Fin (m+1) → M) (c a : M) :
    cut (fun j => c*t j) a = c*cut t a := by
  simp only [cut,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem cut_sub (s t : Fin (m+1) → M) (a : M) :
    cut (fun j => s j - t j) a = cut s a - cut t a := by
  simp only [cut,mul_sub,sum_sub_distrib]

theorem cut_vanish {a : Fin (m+1) → M} (ha : Function.Injective a)
    (ht : ∀ i, cut t (a i) = 0) : t = 0 := by
  let V := Matrix.vandermonde a
  have he : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ha))
  funext i
  have hh : (∑ j, V⁻¹ i j * cut t (a j)) = t i := by
    have hc (j) : cut t (a j) = ∑ l, V j l * t l := by
      simp only [cut,V,Matrix.vandermonde_apply]
    simp only [hc,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,← Matrix.mul_apply,he,Matrix.one_apply]
    simp [ite_mul]
  simpa [ht] using hh.symm

def Sol (x : Fin n → M) (t : Fin (m+1) → M) : Prop :=
  t 0 = 1 ∧ Moments m (cut t ∘ x)

open MvPolynomial in
theorem cut_exists [IsAlgClosed M] (x : Fin n → M) (m : ℕ) :
    ∃ t : Fin (m+1) → M, t ≠ 0 ∧ Moments m (cut t ∘ x) := by
  let p (j : Fin m) : MvPolynomial (Fin (m+1)) M :=
    ∑ i, (∑ l : Fin (m+1), C (x i ^ l.val) * X l) ^ (j.val+1)
  have he (t : Fin (m+1) → M) (j : Fin m) :
      aeval t (p j) = ∑ i, (cut t ∘ x) i ^ (j.val+1) := by
    simp only [p,cut,Function.comp_apply,map_sum,map_pow,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply]
  have hz (j : Fin m) : aeval (0 : Fin (m+1) → M) (p j) = 0 := by
    rw [he];simp [cut]
  obtain ⟨t,hn,ht⟩ := common_zero p hz (by omega)
  exact ⟨t,hn,fun j => (he t j).symm.trans (ht j)⟩

end Septic.Cost
