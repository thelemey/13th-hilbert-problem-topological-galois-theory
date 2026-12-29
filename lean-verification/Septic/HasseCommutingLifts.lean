import Septic.HasseStabilizer

/-! Записка 55. §5. Два продолжения на одной нумерации отличаются ровно транспозицией сливающихся меток. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Cycles
variable [CharP k 17] [IsAlgClosed k] {x : Label → k} {g u : Perm Label} {t : Fin 18}

theorem difference_swap (hx : FiberAction t x g) (hu : FiberAction t x u)
    (hn : g.sign ≠ u.sign) :
    ∃ i j : Label, i ≠ j ∧ x i = x j ∧ u = swap i j * g ∧ u = g * swap i j := by
  have hne : u ≠ g := fun h => hn (congrArg Perm.sign h.symm)
  have he (l : Label) : x (u l) = x (g l) := (hu.2 l).trans (hx.2 l).symm
  have hr (l : Label) : x ((u*g⁻¹) l) = x l := by
    rw [Perm.mul_apply,he,Perm.apply_inv_self]
  have hl (l : Label) : x ((g⁻¹*u) l) = x l := by
    apply Frobenius.power_inj
    dsimp only
    rw [← hx.2,Perm.mul_apply,Perm.apply_inv_self,hu.2]
  have hn' : u*g⁻¹ ≠ 1 := mt mul_inv_eq_one.mp hne
  obtain ⟨i,j,hij,heq,hs⟩ := unique_transposition hx hr hn'
  refine ⟨i,j,hij,heq,?_,?_⟩
  · rw [← hs _ hr hn',inv_mul_cancel_right]
  rw [← hs _ hl (mt inv_mul_eq_one.mp (Ne.symm hne)),mul_inv_cancel_left]

theorem same_value {h : Perm Label} (hs : u.sign = h.sign)
    (hc : ∀ m, countFixed u m = countFixed h m) (four : Bool) :
    exteriorValue u four = exteriorValue h four := by
  simp only [exteriorValue,pairCharacter,hs,hc]

theorem lifts (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] (t : Fin 18)
    (ht : t.val = 11 ∨ t.val = 12) :
    ∃ (x : Label → k) (g : Perm Label) (i j : Label), i ≠ j ∧ x i = x j ∧
      FiberAction t x g ∧ FiberAction t x (swap i j * g) ∧ swap i j * g = g * swap i j ∧
      ∀ four, 2 * Cycles.average four t.val = exteriorValue g four + exteriorValue (swap i j * g) four := by
  obtain ⟨x,g,hx,_,hs,he⟩ := fiber_character k t false
  obtain ⟨y,h,hy,_,hs',he'⟩ := fiber_character k t true
  obtain ⟨u,hu,hp,hc⟩ := relabel hx hy
  have hn : g.sign ≠ u.sign := by
    intro hn
    have hh := congrArg Units.val (hn.trans hp)
    rw [hs,hs'] at hh
    rcases ht with ht|ht <;> rw [ht] at hh <;> exact absurd hh (by decide)
  obtain ⟨i,j,hij,hij',ha,hb⟩ := difference_swap hx hu hn
  refine ⟨x,g,i,j,hij,hij',hx,ha ▸ hu,ha.symm.trans hb,fun four => ?_⟩
  rw [← ha,same_value hp hc,he,he',Cycles.averaging,Cycles.both]


end Wedges

end Septic.HasseWitt
