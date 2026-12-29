import Septic.HasseCycleRoots

/-! Записка 55. §5. Один неприводимый блок даёт один цикл на всех его корнях. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

omit [CharP k 17] in
theorem split_by_values {ι : Type} [Fintype ι] {p : k[X]} (hp : p.Monic)
    (hd : p.natDegree = Fintype.card ι) {x : ι → k} (hi : Function.Injective x)
    (he : ∀ i, p.eval (x i) = 0) : p = ∏ i, (X-C (x i)) := by
  let s := (univ : Finset ι).val.map x
  have hn : s.Nodup := (univ : Finset ι).nodup.map hi
  have hc : s.card = p.natDegree := by rw [hd];exact Multiset.card_map ..
  have hl : s ≤ p.roots := by
    apply (Multiset.le_iff_subset hn).mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_roots hp.ne_zero).mpr (he i)
  have hh := Multiset.eq_of_le_of_card_le hl ((card_roots' p).trans_eq hc.symm)
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hh ▸ hc)
  rw [← hh] at h
  unfold s at h
  rw [Multiset.map_map] at h
  exact h.symm

omit [CharP k 17] in
theorem rotated {n : ℕ} {a : k} (ha : ExactPeriod a (n+1)) (i : Fin (n+1)) :
    sequence a (finRotate (n+1) i).val = (sequence a i.val)^17 := by
  rw [coe_finRotate,sequence,sequence,← pow_mul,← pow_succ]
  split
  · subst i
    simpa using ha.1.symm
  rfl

theorem orbit_splitting [IsAlgClosed k] {o : Orbit} (ho : o.valid = true) :
    ∃ x : Fin o.size → k, Function.Injective x ∧
      ev (X:k[X]) o.poly = ∏ i, (X - C (x i)) ∧ ∀ i, x (finRotate o.size i) = (x i)^17 := by
  obtain ⟨hm,hd⟩ := ev_monic (k:=k) o.lower
  have hn : (ev (X:k[X]) o.poly).natDegree = o.size := by
    have hl := Orbit.length ho
    rw [Orbit.poly,List.length_append,List.length_singleton] at hl
    exact hd.trans (Nat.succ.inj hl)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (ev (X:k[X]) o.poly)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hn,Orbit.size];omega)))
  have he : ev a o.poly = 0 := (ev_eval _ _).symm.trans ha
  have ht := Orbit.period ho he
  refine ⟨_,ht.distinct,split_by_values hm (hn.trans (Fintype.card_fin _).symm) ht.distinct ?_,
    rotated ht⟩
  intro i
  exact (ev_eval _ _).trans (ev_sequence he i.val)

end Cycles

end Septic.HasseWitt
