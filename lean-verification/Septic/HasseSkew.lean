import Septic.HasseDirect
import Septic.HasseTailValues
import Septic.HasseTriangle

/-! Записка 55. §3. Разделимость обеих свёрток на всём пространстве матриц с нулевыми суммами строк. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

def skew (k : Type) [Field k] : Submodule k (Label → Label → k) where
  carrier := {W | Frobenius.Balanced W}
  zero_mem' := by constructor <;> simp
  add_mem' := balanced_add
  smul_mem' a W h := by
    change Frobenius.Balanced W at h
    constructor
    · intro i j
      simp only [Pi.smul_apply,h.skew i j,smul_neg]
    · intro i
      simp only [Pi.smul_apply,← smul_sum,h.rows,smul_zero]

abbrev Skew (k : Type) [Field k] := ↥(skew k)

theorem balanced (W : Skew k) : Frobenius.Balanced W.val := W.property

def pull (k : Type) [Field k] (g : Perm Label) : Skew k →ₗ[k] Skew k where
  toFun W := ⟨fun i j => W.val (g i) (g j),by
    constructor
    · exact fun i j => (balanced W).skew _ _
    · exact fun i => (Equiv.sum_comp g (W.val (g i))).trans ((balanced W).rows _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contraction_pull (W : Skew k) (g : Perm Label) (four : Bool)
    (v : Positions four → Label → k) :
    contraction W.val four (fun a l => v a (g⁻¹ l)) =
      characterSign k four g⁻¹ * contraction (pull k g W).val four v := by
  rw [contraction_apply,contraction_apply,Finset.mul_sum]
  rw [← Equiv.sum_comp g]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp g,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [permute_kernel,Perm.inv_apply_self,Perm.inv_apply_self,mul_left_comm]
  rfl

variable [CharP k 17]

theorem triangle_all (W : Skew k) (hz : contraction W.val true = 0)
    (i j l : Label) : W.val i j + W.val j l + W.val l i = 0 := by
  have hw := balanced W
  by_cases hij : i = j
  · subst j
    rw [hw.diagonal (k:=k) i,zero_add,hw.skew i l,add_neg_cancel]
  by_cases hjl : j = l
  · subst l
    rw [hw.diagonal (k:=k) j,add_zero,hw.skew i j,add_neg_cancel]
  by_cases hil : i = l
  · subst l
    rw [hw.diagonal (k:=k) i,add_zero,hw.skew i j,add_neg_cancel]
  let a : Triple := ⟨![0,1,2],by
    intro x y
    fin_cases x <;> fin_cases y <;> decide⟩
  let b : Triple := ⟨![i,j,l],by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [hij,hjl,hil,Ne.symm hij,Ne.symm hjl,Ne.symm hil]⟩
  obtain ⟨g,hg⟩ := moveTriple a b
  have ha : g.val 0 = i := DFunLike.congr_fun hg 0
  have hb : g.val 1 = j := DFunLike.congr_fun hg 1
  have hc : g.val 2 = l := DFunLike.congr_fun hg 2
  have hp := contraction_pull W g.val true (tailRows k)
  rw [hz,AlternatingMap.zero_apply,triangle_value (balanced _),eq_comm] at hp
  have hn := left_ne_zero_of_mul_eq_one (character_square k true g.val⁻¹)
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)).resolve_left (two_ne k)
  change W.val (g.val 0) (g.val 1) + W.val (g.val 1) (g.val 2) + W.val (g.val 2) (g.val 0) = 0 at he
  rwa [ha,hb,hc] at he

theorem contract_zero (W : Skew k) (hz : contraction W.val four = 0) : W = 0 := by
  apply Subtype.ext
  cases four
  · exact direct_injective (balanced W) hz
  funext i j
  have he := sum_eq_zero (s:=univ) (fun l _ => triangle_all W hz i j l)
  rw [sum_add_distrib,sum_add_distrib,(balanced W).rows,(balanced W).cols,add_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  exact (mul_eq_zero.mp he).resolve_left (seven_ne k)


end Wedges

end Septic.HasseWitt
