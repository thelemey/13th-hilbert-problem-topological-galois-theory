import Septic.HasseInvariantTrace
import Septic.HasseCommutingLifts

/-! Записка 55. §5. Вклад каждого из двух разветвлённых слоёв равен следу на инвариантах транспозиции. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

theorem act_mul (k : Type) [Field k] (four : Bool) (g h : Perm Label) :
    act k four (g*h) = (act k four g).comp (act k four h) := by
  have he : permute k (g*h) = (permute k g).comp (permute k h) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [act,act,act,he,exteriorPower.map_comp]

theorem act_swap (k : Type) [Field k] (four : Bool) (i j : Label) (x : Exterior k four) :
    act k four (swap i j) (act k four (swap i j) x) = x := by
  have he : permute k 1 = LinearMap.id := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    rfl
  rw [← LinearMap.comp_apply,← act_mul,swap_mul_self,act,he,exteriorPower.map_id,LinearMap.id_apply]

theorem commuting (k : Type) [Field k] (four : Bool) {s g : Perm Label}
    (h : s*g = g*s) (x : Exterior k four) :
    act k four s (act k four g x) = act k four g (act k four s x) := by
  rw [← LinearMap.comp_apply,← act_mul,h,act_mul,LinearMap.comp_apply]

theorem ramified_trace (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    (t : Fin 18) (ht : t.val = 11 ∨ t.val = 12) :
    ∃ (x : Label → k) (g : Perm Label) (i j : Label) (h : swap i j * g = g * swap i j),
      i ≠ j ∧ x i = x j ∧ Cycles.FiberAction t x g ∧ Cycles.FiberAction t x (swap i j * g) ∧
      ∀ four, (∑ I : Parts four, Cycles.contribution k t I) =
        LinearMap.trace k _ (induced (commuting k four h)) := by
  obtain ⟨x,g,i,j,hij,he,hx,hu,h,ha⟩ := lifts k t ht
  refine ⟨x,g,i,j,h,hij,he,hx,hu,fun four => ?_⟩
  letI := finite_exterior k four
  rw [Cycles.sum_at,fixed_trace (act_swap k four i j),← act_mul,character,character,
    eq_div_iff (two_ne k),mul_comm]
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_ofNat] using
    congrArg (Int.cast (R:=k)) (ha four)

theorem ordinary_trace (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    (t : Fin 18) (ht : ¬ (t.val = 11 ∨ t.val = 12)) :
    ∃ (x : Label → k) (g : Perm Label), Cycles.FiberAction t x g ∧
      ∀ four, (∑ I : Parts four, Cycles.contribution k t I) = LinearMap.trace k _ (act k four g) := by
  obtain ⟨x,g,hx,_,_,he⟩ := Cycles.fiber_character k t false
  refine ⟨x,g,hx,fun four => ?_⟩
  rw [Cycles.sum_at,character,he]
  have hh := Cycles.averaging t four
  simp only [Cycles.both,Cycles.liftLengths,if_neg ht] at hh
  rw [Cycles.liftLengths,if_neg ht]
  exact congrArg (Int.cast (R:=k)) (by omega)


end Wedges

end Septic.HasseWitt
