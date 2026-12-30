import Septic.CostRank

/-! Записка 60. §2. Разложение по орбитам с точным множителем от ядра проекции. -/
namespace Septic.Cost
open Finset Torus
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {T : Type} [Finite T] [MulAction G T] {d n : ℕ}

noncomputable def indexGcd (A : Type) [CommGroup A] [Finite A] (d : ℕ) : ℕ :=
  letI := Fintype.ofFinite (Subgroup A)
  (univ.filter fun B : Subgroup A => Group.rank B ≤ d).gcd Subgroup.index

theorem gcd_factor (B : Subgroup A) (hb : Group.rank B ≤ d) : indexGcd A d ∣ B.index := by
  letI := Fintype.ofFinite (Subgroup A)
  exact Finset.gcd_dvd (f:=Subgroup.index) (mem_filter.mpr ⟨mem_univ B,hb⟩)

theorem factor_gcd (h : ∀ B : Subgroup A, Group.rank B ≤ d → n ∣ B.index) :
    n ∣ indexGcd A d := by
  letI := Fintype.ofFinite (Subgroup A)
  apply Finset.dvd_gcd
  exact fun B hb => h B (mem_filter.mp hb).2

def IndexSum (A : Type) [CommGroup A] [Finite A] (d n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : ι → Subgroup A) (c : ι → ℕ),
    (∀ i, Group.rank (B i) ≤ d) ∧ (∀ i, 0 < c i) ∧ n = ∑ i, (B i).index * c i

theorem IndexSum.divides (h : IndexSum A d n) : indexGcd A d ∣ n := by
  obtain ⟨ι,_,B,c,hb,_,rfl⟩ := h
  exact dvd_sum fun i _ => dvd_mul_of_dvd_left (gcd_factor _ (hb i)) _

omit [Finite G] in
theorem index_projection (π : G →* A) (hp : Function.Surjective π) (H : Subgroup G) :
    H.index = (H.map π).index * H.relIndex π.ker := by
  let K := π.ker
  have he : K.relIndex H * H.index = H.relIndex K * K.index := by
    rw [← Subgroup.inf_relIndex_left H K,Subgroup.relIndex_mul_index inf_le_left,
      ← Subgroup.inf_relIndex_right H K,Subgroup.relIndex_mul_index inf_le_right]
  have hk : K.relIndex H * (H ⊔ K).index = K.index := by
    rw [← Subgroup.relIndex_sup_right H K,Subgroup.relIndex_mul_index le_sup_right]
  rw [Subgroup.index_map,π.range_eq_top_of_surjective hp,Subgroup.index_top,mul_one]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < K.relIndex H from Nat.card_pos)
  rw [he,← mul_assoc,hk,mul_comm]

theorem orbit_indices (π : G →* A) (hp : Function.Surjective π)
    (h : ∀ t : T, Group.rank ((MulAction.stabilizer G t).map π) ≤ d) :
    IndexSum A d (Nat.card T) := by
  let ι := MulAction.orbitRel.Quotient G T
  letI := Fintype.ofFinite ι
  let H (i : ι) := MulAction.stabilizer G i.out
  refine ⟨ι,inferInstance,fun i => (H i).map π,fun i => (H i).relIndex π.ker,
    fun i => h i.out,fun _ => Nat.card_pos,?_⟩
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G T),Nat.card_sigma]
  exact sum_congr rfl fun i _ => index_projection π hp (H i)

end Septic.Cost
