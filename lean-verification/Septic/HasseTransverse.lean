import Septic.HasseVertical

/-! Записка 55. §2. В любой точке с кратным корнем кратность по параметру равна единице, а по переменной корня равна двум. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)
variable [CharP k 17] [IsAlgClosed k] (m : Cover k t z)

open Ninety Equiv

include m

theorem Cover.critical (a b : k) (hm : 1 < (family a).rootMultiplicity b) :
    (disc (X:k[X])).IsRoot a ∧ (family a).rootMultiplicity b = 2 ∧
      (vertical b).rootMultiplicity a = 1 := by
  letI := charP_of_injective_algebraMap' k M 17
  obtain ⟨w,hv⟩ := place_exists m.properties.1 m.trans a
  obtain ⟨u,hu,he⟩ := reduction m.roots m.properties.1 hv
  let S := univ.filter (fun r => u r = b)
  have hc : S.card = (family a).rootMultiplicity b := by unfold S;rw [fiber_card,he]
  have hs : S ⊆ repeated a u := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rwa [(mem_filter.mp hr).2]
  have hs' : 1 < S.card := by omega
  obtain ⟨r,hr,l,hl,hrl⟩ := one_lt_card.mp hs'
  have ha : (disc (X:k[X])).IsRoot a := by
    by_contra hn
    exact hrl ((m.ordinary hv hu hn).1 ((mem_filter.mp hr).2.trans (mem_filter.mp hl).2.symm))
  obtain ⟨i,j,g,hij,hg,_,hp,hd⟩ := m.branching hv hu he ha
  have hc' : S = {i,j} := by
    rw [hp] at hs
    exact eq_of_subset_of_card_le hs (by rw [show ({i,j} : Finset Label).card = 2 by simp [hij]];omega)
  have hi : u i = b := (mem_filter.mp (show i ∈ S by rw [hc'];simp)).2
  obtain ⟨ho,ho'⟩ := m.local_parameter g (by rw [hg,swap_apply_left])
    (hi ▸ hu i : Value w (z i) b) hd
  have hn (r) (_ : r ∈ (univ : Finset Label)) (hr : r ∉ S) :
      placeOrder w.val (algebraMap k M b-z r) = 0 := by
    have hu' := vsub (value_const w b) (hu r)
    unfold Value at hu'
    apply hu'.order_zero
    rw [Ne,map_eq_zero_iff _ (constResidue w).injective,sub_eq_zero]
    exact fun hh => hr (mem_filter.mpr ⟨mem_univ _,hh.symm⟩)
  have hh := m.vertical_sum hv b
  rw [← sum_subset (subset_univ S) hn,hc',sum_pair hij,ho,ho',(m.ramified hv ha).1] at hh
  rw [hc',show ({i,j} : Finset Label).card = 2 by simp [hij]] at hc
  exact ⟨ha,hc.symm,by omega⟩

end Septic.HasseWitt
