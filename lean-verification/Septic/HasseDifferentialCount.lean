import Septic.HasseStaircase

/-! Записка 55. §4. Число допустимых дифференциалов. Симметрия весов и единственность крайнего монома. -/
namespace Septic.HasseWitt
open Finset Polynomial Equiv
open scoped Classical
variable {M : Type} [Field M] {z : Label → M}

namespace Interpolation

abbrev Levels (u : Index) := ↥(Ico 1 (21 - weight u))
abbrev Mode := Σ u : Index, Levels u

def reflect (u : Index) : Index := fun i =>
  ⟨Bound i - (u i).val,Nat.lt_succ_of_le (Nat.sub_le ..)⟩

theorem flip_weight (u : Index) : weight (reflect u) + weight u = 21 := by
  rw [weight,weight,← sum_add_distrib,← total]
  exact sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.le_of_lt_succ (u i).isLt)

def reflection : Index ≃ Index where
  toFun := reflect
  invFun := reflect
  left_inv u := funext fun i => Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ (u i).isLt))
  right_inv u := funext fun i => Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ (u i).isLt))

def highest : Index := fun i => ⟨Bound i,Nat.lt_succ_self _⟩

theorem weight_full (u : Index) : weight u = 21 ↔ u = highest := by
  constructor
  · intro h
    have hh := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun i => (u i).val) (g:=Bound)
      (fun i _ => Nat.le_of_lt_succ (u i).isLt)).mp (h.trans total.symm)
    exact funext fun i => Fin.ext (hh i (mem_univ i))
  rintro rfl
  exact total

theorem level_count (u : Index) :
    Fintype.card (Levels u) + weight u = 20 + if u = highest then 1 else 0 := by
  rw [Fintype.card_coe,Nat.card_Ico]
  have := weight_le u
  by_cases he : u = highest
  · rw [if_pos he,(weight_full u).mpr he]
  rw [if_neg he]
  have hn := (weight_full u).not.mpr he
  omega

theorem dimension_sum {ι : Type} [Fintype ι] [DecidableEq ι] (w b : ι → ℕ)
    (e : ι ≃ ι) (x : ι) (hn : Fintype.card ι = 5040)
    (hw : ∀ i, w (e i) + w i = 21)
    (hb : ∀ i, b i + w i = 20 + if i = x then 1 else 0) : ∑ i, b i = 47881 := by
  have he := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => hw i)
  rw [sum_add_distrib,Equiv.sum_comp e,sum_const,card_univ,hn,smul_eq_mul] at he
  have hh := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => hb i)
  simp only [sum_add_distrib,sum_const,card_univ,hn,smul_eq_mul,Finset.sum_ite_eq',
    mem_univ,if_true] at hh
  omega

theorem mode_count : Fintype.card Mode = 47881 := by
  rw [Fintype.card_sigma]
  exact dimension_sum weight (fun u => Fintype.card (Levels u)) reflection highest
    size flip_weight level_count

end Interpolation

end Septic.HasseWitt
