import Septic.MotionsFamily
import Septic.MotionsSymmetric

/-! Записка 61. §4. Перечисление корней со всеми кратностями и точные формулы Виета вне t = 1. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

noncomputable def pencilPoly (n : ℕ) (f : M[X]) (t : Ω) : Polynomial Ω :=
  f.map (algebraMap M Ω) - C t * X^n

theorem pencil_eval (n : ℕ) (f : M[X]) (t z : Ω) :
    (pencilPoly n f t).eval z = aeval z f - t*z^n := by
  rw [pencilPoly,eval_sub,eval_map_algebraMap,eval_mul,eval_C,eval_pow,eval_X]

omit [Field Ω] in
theorem enumerate_multi {s : Multiset Ω} (hs : s.card = n) :
    ∃ x : Fin n → Ω, Finset.univ.val.map x = s := by
  subst n
  induction s using Quot.inductionOn with
  | h l =>
    change ∃ x : Fin l.length → Ω, Finset.univ.val.map x = (l : Multiset Ω)
    exact ⟨l.get,by rw [Fin.univ_val_map,List.ofFn_get]⟩

namespace Family
variable (h : Family k n m f)
include h

theorem pencil_degree (ht : t ≠ 1) :
    (pencilPoly n f t).natDegree = n ∧ (pencilPoly n f t).leadingCoeff = 1-t := by
  have hc : (pencilPoly n f t).coeff n = 1-t := by
    rw [pencilPoly,coeff_sub,coeff_map,h.top n h.lt,if_pos rfl,map_one,coeff_C_mul,
      coeff_X_pow_self,mul_one]
  have hd : (pencilPoly n f t).natDegree = n := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (hc ▸ sub_ne_zero.mpr ht.symm))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [pencilPoly,coeff_sub,coeff_map,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hi),
      map_zero,coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,sub_zero]
  exact ⟨hd,by rw [leadingCoeff,hd,hc]⟩

theorem enumerate_pencil [IsAlgClosed Ω] (ht : t ≠ 1) :
    ∃ x : Fin n → Ω, Finset.univ.val.map x = (pencilPoly n f t).roots := by
  apply enumerate_multi
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits _),(h.pencil_degree ht).1]

theorem vieta_pencil (ht : t ≠ 1) (hx : Finset.univ.val.map x = (pencilPoly n f t).roots)
    (i : Fin n) : aeval (1-t)⁻¹ (vietaInput n f i) =
      (Finset.univ.val.map x).esymm (i.val+1) := by
  obtain ⟨hd,hl⟩ := h.pencil_degree ht
  have hi : n-(i.val+1) < n := by omega
  have hr : (pencilPoly n f t).roots.card = (pencilPoly n f t).natDegree := by
    rw [← hx,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin,hd]
  have he := coeff_eq_esymm_roots_of_card hr (k:=n-(i.val+1)) (by omega)
  rw [hl,hd,show n-(n-(i.val+1)) = i.val+1 by omega] at he
  have hc : (pencilPoly n f t).coeff (n-(i.val+1)) =
      algebraMap M Ω (f.coeff (n-(i.val+1))) := by
    rw [pencilPoly,coeff_sub,coeff_map,coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,sub_zero]
  rw [hc] at he
  rw [vietaInput,map_mul,aeval_C,map_mul,map_pow,map_neg,map_one,aeval_X,hx,he]
  have hn : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hs : ((-1 : Ω)^(i.val+1))^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul];simp
  field_simp
  linear_combination ((pencilPoly n f t).roots.esymm (i.val+1)) * hs

end Family

end Septic.Motions
