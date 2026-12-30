import Septic.PriceJMColumns

/-! Записка 58. §8. Выделение одной разности коэффициентов двумя тройными циклами. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

def EvenAction (p : G →* S) (χ : G →* k) : Prop :=
  ∀ g ∈ A, ∃ h, p h = g ∧ χ h = 1

variable {y : Letter → k}

theorem Columns.relation (hu : Columns ρ p χ u) (hp : EvenAction p χ)
    (hy : ∑ i, y i • u i = 0) {g : S} (hg : g ∈ A) :
    ∑ i, y i • u (g i) = 0 := by
  obtain ⟨h,rfl,hc⟩ := hp g hg
  have he := congrArg (ρ h) hy
  simpa only [map_sum,map_smul,hu _ _,hc,one_smul,map_zero] using he

theorem spare : ∀ a b d : Letter, ∃ c e : Letter,
    c ≠ a ∧ c ≠ b ∧ c ≠ d ∧ e ≠ a ∧ e ≠ b ∧ e ≠ d ∧ e ≠ c := by decide +kernel

theorem Columns.force (hu : Columns ρ p χ u) (hp : EvenAction p χ)
    (hy : ∑ i, y i • u i = 0) {a b d : Letter} (hne : y b ≠ y a)
    (ha : d ≠ a) (hb : d ≠ b) : u d = u a := by
  obtain ⟨c,e,hca,hcb,hcd,hea,heb,hed,hec⟩ := spare a b d
  have hab : a ≠ b := fun h => hne (congrArg y h.symm)
  let σ : S := swap a b * swap a c
  let τ : S := swap a d * swap d e
  have hs : σ ∈ A := by
    rw [mem_alternatingGroup,show σ = swap a b * swap a c from rfl,
      map_mul,sign_swap hab,sign_swap hca.symm,neg_mul_neg,one_mul]
  have ht : τ ∈ A := by
    rw [mem_alternatingGroup,show τ = swap a d * swap d e from rfl,
      map_mul,sign_swap ha.symm,sign_swap hed.symm,neg_mul_neg,one_mul]
  let w (i : Letter) := u (τ i) - u i
  have hwa : w a = u d - u a := by
    simp only [w,τ,Perm.mul_apply,swap_apply_of_ne_of_ne ha.symm hea.symm,swap_apply_left]
  have hwb : w b = 0 := by
    simp only [w,τ,Perm.mul_apply,swap_apply_of_ne_of_ne hb.symm heb.symm,
      swap_apply_of_ne_of_ne hab.symm hb.symm,sub_self]
  have hwc : w c = 0 := by
    simp only [w,τ,Perm.mul_apply,swap_apply_of_ne_of_ne hcd hec.symm,
      swap_apply_of_ne_of_ne hca hcd,sub_self]
  have hs₁ : σ a = c := by simp [σ,swap_apply_of_ne_of_ne hca hcb]
  have hs₂ : σ b = a := by simp [σ,swap_apply_of_ne_of_ne hab.symm hcb.symm]
  have hs₃ : σ c = b := by simp [σ]
  let z (i : Letter) := y i • (w (σ i) - w i)
  have he : ∑ i, z i = 0 := by
    have hh := hu.relation hp hy (A.mul_mem ht hs)
    simp only [Perm.mul_apply] at hh
    simp only [z,w,smul_sub,sum_sub_distrib,hh,hu.relation hp hy hs,
      hu.relation hp hy ht,hy,sub_self]
  have hsmall : ∑ i ∈ ({a,b} : Finset Letter), z i = 0 := by
    rw [← he]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    by_cases h : i = c
    · simp [h,z,hs₃,hwb,hwc]
    have hσ : σ i = i := by
      rw [show σ = swap a b * swap a c from rfl,Perm.mul_apply,
        swap_apply_of_ne_of_ne hi.1 h,swap_apply_of_ne_of_ne hi.1 hi.2]
    simp [z,hσ]
  rw [sum_pair hab] at hsmall
  simp only [z,hs₁,hs₂,hwa,hwb,hwc,zero_sub,smul_neg,sub_zero] at hsmall
  have hz : (y b - y a) • (u d - u a) = 0 := by
    rw [sub_smul,sub_eq_neg_add]
    exact hsmall
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

theorem Columns.constant (hu : Columns ρ p χ u) (hp : EvenAction p χ)
    (hy : ∑ i, y i • u i = 0) (hn : ∃ i j, u i ≠ u j) :
    ∀ a b, y a = y b := by
  intro a b
  by_contra he
  obtain ⟨c,_,hca,hcb,_⟩ := spare a b a
  have hab := (hu.force hp hy (Ne.symm he) hca hcb).symm.trans (hu.force hp hy he hcb hca)
  have he' (i) : u i = u a := by
    by_cases hi : i = a
    · exact congrArg u hi
    by_cases hj : i = b
    · exact (congrArg u hj).trans hab.symm
    exact hu.force hp hy (Ne.symm he) hi hj
  obtain ⟨i,j,hij⟩ := hn
  exact hij ((he' i).trans (he' j).symm)

end JM

end Septic.Price
