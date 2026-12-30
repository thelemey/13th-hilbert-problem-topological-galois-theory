import Septic.TorusSignals
import Septic.TorusOddSylow

/-! Записка 57. §4. Спуск общей ориентированной септики после расширения степени, взаимно простой с нечётным p. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}
variable {p : ℕ}

open Descent

theorem prime_upper [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) (hp : p.Prime) (ho : Odd p) :
    PrimeDescent ((orientation 7).base k x) x p (7/p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := (orientation 7).base k x
  let L := generated K x
  let z := inside K x
  obtain ⟨hd,hg,π,hπ⟩ := oriented_group hi
  obtain ⟨e⟩ := primeTracks p
  obtain ⟨χ⟩ := root_character k p
  let f := π.symm.toMonoidHom.comp (evenCycles e ho)
  have hf : Function.Injective f := π.symm.injective.comp (evenCycles_injective e ho)
  let H := f.range
  have hn : Nat.card (L ≃ₐ[K] L) = 2520 := (Nat.card_congr π.toEquiv).trans order_A7
  refine ⟨fixedBase H,fixedBase_le H,?_,?_⟩
  · rw [fixedBase_degree]
    exact shifts_index hn hp ho f hf
  let ρ := A7.subtype.comp (π.toMonoidHom.comp H.subtype)
  let j := L.val.restrictScalars k
  have ha : AlgebraicIndependent k z := AlgebraicIndependent.of_comp j hi
  have hv (g : H) (i : Label) : g.val (signals e χ z i) = signals e χ z (ρ g i) := by
    let s := g.val.toAlgHom.restrictScalars k
    have hh : s ∘ z = z ∘ ρ g := funext (hπ g.val)
    have hr : ∃ b, ρ g = roll e b := by
      obtain ⟨b,hb⟩ := g.property
      refine ⟨b,?_⟩
      change (π g.val).val = _
      rw [← hb,show f b = π.symm (evenCycles e ho b) from rfl,π.apply_symm_apply]
      rfl
    obtain ⟨b,hb⟩ := hr
    change (s ∘ signals e χ z) i = (signals e χ z ∘ ρ g) i
    rw [signals_map,hh,hb,signals_equivariant]
  refine equivariant_descent H le_sup_left z (fun _ => rfl) hi.injective ρ
    (fun g => hπ g.val) _ (signals_injective e χ ha) hv ?_
  change Algebra.trdeg k (unorderedField k (j ∘ signals e χ z)) ≤ _
  rw [signals_map]
  exact signals_bound e χ x

end Septic.Torus
