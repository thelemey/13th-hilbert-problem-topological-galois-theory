import Septic.FrobeniusBranches

/-! Записка 54. §4. Стратификация геометрических слоёв по кратности. Над 13 ровно две двойные и три простые точки. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {x a b s : R}

noncomputable def fiber (s : R) : Finset R := (poly 14 s).roots.toFinset

omit [CharP R 17] in
theorem in_fiber : x ∈ fiber s ↔ Ninety.f 14 x = s := by
  rw [fiber,Multiset.mem_toFinset,mem_roots (poly_monic 14 s).ne_zero,root_iff]

omit [CharP R 17] in
theorem total_fiber [IsAlgClosed R] (s : R) :
    ∑ t ∈ fiber s, (poly 14 s).rootMultiplicity t = 7 := by
  simp only [fiber,← count_roots,Multiset.toFinset_sum_count_eq,
    splits_iff_card_roots.mp (IsAlgClosed.splits _),poly_degree]

theorem critical_roots (hp : BranchPair (14:R) a b) :
    q 14 x = 0 ↔ x = a ∨ x = b := by
  simp [hp.fact,mul_eq_zero,seven_ne R,sub_eq_zero]

theorem ordinary_fiber [IsAlgClosed R] (hs : s ≠ 0) (hh : s ≠ 13) :
    (fiber s).card = 7 ∧ ∀ x ∈ fiber s, (poly 14 s).rootMultiplicity x = 1 := by
  have he (x) (hx : x ∈ fiber s) : (poly 14 s).rootMultiplicity x = 1 := by
    have hu := in_fiber.mp hx
    rw [nonzero_index hs hu,if_neg (fun h => hh (hu.symm.trans (at_critical h)))]
  refine ⟨?_,he⟩
  have ht := total_fiber s
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at ht
  exact ht

theorem critical_fiber [IsAlgClosed R] (hp : BranchPair (14:R) a b) :
    ∃ S : Finset R, S.card = 3 ∧ a ∉ S ∧ b ∉ S ∧
      fiber (13:R) = insert a (insert b S) ∧ (poly 14 13).rootMultiplicity a = 2 ∧
      (poly 14 13).rootMultiplicity b = 2 ∧ ∀ x ∈ S, (poly 14 13).rootMultiplicity x = 1 := by
  have ha := (critical_roots hp (x:=a)).mpr (.inl rfl)
  have hb := (critical_roots hp (x:=b)).mpr (.inr rfl)
  let T := (fiber (13:R)).erase a
  let S := T.erase b
  have hm : a ∈ fiber (13:R) := in_fiber.mpr (at_critical ha)
  have hn : b ∈ T := mem_erase.mpr ⟨hp.diff.symm,in_fiber.mpr (at_critical hb)⟩
  have h₁ : a ∉ T := notMem_erase _ _
  have h₂ : b ∉ S := notMem_erase _ _
  have h₃ : a ∉ S := fun h => h₁ (mem_of_mem_erase h)
  have he (x) (hx : x ∈ S) : (poly 14 13).rootMultiplicity x = 1 := by
    obtain ⟨hx',ht⟩ := mem_erase.mp hx
    obtain ⟨hx'',hf⟩ := mem_erase.mp ht
    rw [nonzero_index (thirteen_ne R) (in_fiber.mp hf),if_neg (mt (critical_roots hp).mp
      (not_or.mpr ⟨hx'',hx'⟩))]
  have hf : fiber (13:R) = insert a (insert b S) := by
    rw [show insert b S = T from insert_erase hn]
    exact (insert_erase hm).symm
  refine ⟨S,?_,h₃,h₂,hf,critical_order ha,critical_order hb,he⟩
  have ht := total_fiber (13:R)
  rw [hf,sum_insert (by simp [hp.diff,h₃]),sum_insert h₂,critical_order ha,critical_order hb,
    sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at ht
  omega

end Septic.Frobenius
