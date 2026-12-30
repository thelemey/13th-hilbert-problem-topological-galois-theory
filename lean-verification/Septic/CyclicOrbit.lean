import Septic.CyclicCount
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Записка 34, §§3–4. Вклад одной орбиты точек в ветвление
при переходе к фактору по любой циклической подгруппе. -/
namespace Septic.CyclicTarget
open Finset Subgroup MulAction
open scoped Classical
variable {G X : Type} [Group G] [Fintype G] [MulAction G X]

theorem meet_sum (Z I : Subgroup G) (a : G) :
    Nat.card ↥(Z ⊓ I.map (MulAut.conj a).toMonoidHom) - 1 =
      ∑ i ∈ univ.erase (1 : I), if MulAut.conj a i.val ∈ Z then 1 else 0 := by
  let T := univ.filter (fun i : I => MulAut.conj a i.val ∈ Z)
  have hc : T.card = Nat.card ↥(Z ⊓ I.map (MulAut.conj a).toMonoidHom) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    refine card_bij (fun i _ => MulAut.conj a i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,⟨i.val,i.property,rfl⟩⟩
    · exact fun i _ j _ he => Subtype.ext ((MulAut.conj a).injective he)
    intro x hx
    obtain ⟨hz,y,hy,rfl⟩ := (mem_filter.mp hx).2
    exact ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have hm : (1 : I) ∈ T := by simp [T]
  rw [← hc,← card_erase_of_mem hm,← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext i
  simp [T,and_comm]

theorem total_hits (Z I : Subgroup G) :
    (∑ a : G, (Nat.card ↥(Z ⊓ I.map (MulAut.conj a).toMonoidHom) - 1)) =
      ∑ i ∈ univ.erase (1 : I), hits Z i.val := by
  simp_rw [meet_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [hits,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_filter,
    sum_const,smul_eq_mul,mul_one]

theorem sum_action (x : X) (s : Finset X) (hs : ∀ y, y ∈ s ↔ y ∈ orbit G x)
    (w : X → ℕ) :
    (∑ g : G, w (g • x)) = (∑ y ∈ s, w y) * Fintype.card (stabilizer G x) := by
  have hm (g : G) (_ : g ∈ univ) : g • x ∈ s := (hs _).mpr (mem_orbit x g)
  rw [← sum_fiberwise_of_maps_to hm,sum_mul]
  apply sum_congr rfl
  intro y hy
  obtain ⟨a,rfl⟩ := mem_orbit_iff.mp ((hs _).mp hy)
  have he : (univ.filter (fun g : G => g • x = a • x)).card =
      Fintype.card (stabilizer G x) := by
    rw [Fintype.card_subtype]
    refine card_bij (fun g _ => a⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _,mem_stabilizer_iff.mpr (by
        rw [mul_smul,(mem_filter.mp hg).2,inv_smul_smul])⟩
    · exact fun _ _ _ _ h => mul_left_cancel h
    intro g hg
    exact ⟨a*g,mem_filter.mpr ⟨mem_univ _,by
      rw [mul_smul,mem_stabilizer_iff.mp (mem_filter.mp hg).2]⟩,inv_mul_cancel_left _ _⟩
  rw [sum_congr rfl (fun g hg => congrArg w (mem_filter.mp hg).2),sum_const,
    he,smul_eq_mul,mul_comm]

def Capped (B : Bounds) (G : Type) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → Nat.totient (orderOf x) * Nat.card (centralizer ({x} : Set G)) ≤
    B.cap (orderOf x)

theorem orbit_bound {B : Bounds} (hc : Capped B G) (Z : Subgroup G) [IsCyclic Z]
    (x : X) [IsCyclic (stabilizer G x)] (s : Finset X)
    (hs : ∀ y, y ∈ s ↔ y ∈ orbit G x) :
    ∑ y ∈ s, (Nat.card ↥(Z ⊓ stabilizer G y) - 1) ≤
      allowance B (Fintype.card (stabilizer G x)) := by
  rw [allowance,Nat.le_div_iff_mul_le Fintype.card_pos,← sum_action x s hs]
  simp_rw [stabilizer_smul_eq_stabilizer_map_conj]
  rw [total_hits]
  refine sum_orders _ _ (fun i hi => (hits_le _ _).trans ?_)
  rw [← Subgroup.orderOf_coe i]
  exact hc i.val (fun he => hi (Subtype.ext he))

end Septic.CyclicTarget
