import Septic.WildAxisNormal

/-! Записка 56. §5. Полная группа A₇ после любого алгебраического расширения поля пары (a,b). -/
namespace Septic.Wild
open Equiv IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)

private theorem nontrivial_even {G : Subgroup (Perm Label)}
    (h : ∀ i j, ∃ g ∈ G, g i = j) :
    ∃ r : A7, r.val ∈ G ∧ r ≠ 1 := by
  obtain ⟨g,hg,he⟩ := h 0 1
  obtain ⟨s,hs,hf⟩ := h 0 2
  rcases Int.units_eq_one_or g.sign with hu|hu
  · refine ⟨⟨g,Perm.mem_alternatingGroup.mpr hu⟩,hg,fun ha => ?_⟩
    have hh : g = 1 := congrArg Subtype.val ha
    rw [hh] at he
    contradiction
  rcases Int.units_eq_one_or s.sign with hv|hv
  · refine ⟨⟨s,Perm.mem_alternatingGroup.mpr hv⟩,hs,fun ha => ?_⟩
    have hh : s = 1 := congrArg Subtype.val ha
    rw [hh] at hf
    contradiction
  have hh : g⁻¹*s ∈ A7 := Perm.mem_alternatingGroup.mpr (by rw [map_mul,map_inv,hu,hv,inv_mul_cancel])
  refine ⟨⟨_,hh⟩,G.mul_mem (G.inv_mem hg) hs,fun ha => ?_⟩
  have ht : g⁻¹*s = 1 := congrArg Subtype.val ha
  have hy : (1:Label) = 2 := he.symm.trans (by rw [inv_mul_eq_one.mp ht];exact hf)
  contradiction

variable [CharZero Ω] [IsAlgClosed Ω]
include hi hx ht

theorem axis_group : A7 ≤ motions (pairBase K a b) a b c x := by
  let G := motions (pairBase K a b) a b c x
  let N := G.comap (alternatingGroup Label).subtype
  have hn : N.Normal := axis_normal hi hx ht
  letI := simple_A7
  rcases hn.eq_bot_or_eq_top with h|h
  · obtain ⟨r,hr,he⟩ := nontrivial_even (G:=G) (axis_move hi hx ht)
    have hh : r ∈ N := hr
    rw [h,Subgroup.mem_bot] at hh
    exact (he hh).elim
  intro g hg
  exact (show (⟨g,hg⟩ : A7) ∈ N by rw [h];trivial)

end Septic.Wild
