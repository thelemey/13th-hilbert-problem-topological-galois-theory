import Septic.TorusUniversalSplit
import Septic.TorusEvenPairs

/-! Записка 57. §5. Присоединение ориентации за один аргумент и равносильность двух общих задач. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x : Label → Ω} {K : IntermediateField k Ω} {d : ℕ}

theorem power_move {z : Ω} {m : ℕ} (hm : 0 < m) (hz : z^m ∈ K) :
    Move K (K ⊔ k⟮z⟯) 1 := by
  let A := k⟮z^m⟯
  have ht := trdeg_generators k (fun _ : Fin 1 => z^m)
  rw [Set.range_const,Cardinal.mk_fin] at ht
  exact ⟨A,adjoin_simple_le_iff.mpr hz,ht,z,
    IsAlgebraic.of_pow hm (algebraic_mem_of (mem_adjoin_simple_self _ _)),rfl⟩

theorem delta_square_mem [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hi : Function.Injective x) : delta x ^ 2 ∈ unorderedField k x := by
  let B := unorderedField k x
  let L := generated B x
  let z := inside B x
  obtain ⟨hd,hg,π,hπ⟩ := ordered_field k hi
  have he : (delta z ^ 2 : L).val = delta x ^ 2 := by
    change L.val.toRingHom (delta z ^ 2) = _
    rw [map_pow,map_delta];rfl
  rw [← he]
  apply (point_fixed (K:=B) _).mpr
  intro g
  let f := g.toRingEquiv.toRingHom
  have hu : f ∘ z = z ∘ π g := funext (hπ g)
  change f _ = _
  rw [map_pow,map_delta,hu,delta_sq,delta_sq,discriminant_invariant]

theorem orientation_move [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hi : Function.Injective x) :
    Move (unorderedField k x) ((orientation 7).base k x) 1 :=
  power_move (by decide : 0 < 2) (delta_square_mem k hi)

theorem orientation_iff [CharZero Ω] (hi : Function.Injective x) (hd : 1 ≤ d) :
    SplitsAt ((orientation 7).base k x) x d ↔ SplitsAt (unorderedField k x) x d := by
  refine ⟨?_,fun h => h.rebase le_sup_left⟩
  rintro ⟨E,hE,hx⟩
  have he : Bounded (unorderedField k x) ((orientation 7).base k x) d :=
    ⟨[1],by simpa using hd,.cons (orientation_move k hi) (.nil _)⟩
  exact ⟨E,he.trans hE,hx⟩

end Septic.Torus
