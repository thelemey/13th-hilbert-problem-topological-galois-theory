import Septic.FixedArrow
import Septic.MappedVelocities

/-! Записка 51. Спуск на конечнопорождённое подполе при увеличении поля констант. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}
variable {E : IntermediateField k M} {C : IntermediateField E M}
    {X Y T : Label → C}

theorem in_bot (hu : p ∈ E) {q : C} (he : q.val = p) : q ∈ (⊥ : IntermediateField E C) :=
  mem_bot.mpr ⟨⟨p,hu⟩,Subtype.ext he.symm⟩

theorem Arrow.lift (B : Arrow D x y) (hd : D ≤ E) (hx : ∀ i, (X i).val = x i)
    (hy : ∀ i, (Y i).val = y i) : Nonempty (Arrow (⊥ : IntermediateField E C) X Y) := by
  let j := algebraMap E C
  let a := j ⟨B.a,hd B.ha⟩
  let b := j ⟨B.b,hd B.hb⟩
  let c := j ⟨B.c,hd B.hc⟩
  let d := j ⟨B.d,hd B.hd⟩
  refine ⟨a,b,c,d,in_bot (hd B.ha) rfl,in_bot (hd B.hb) rfl,in_bot (hd B.hc) rfl,
    in_bot (hd B.hd) rfl,?_,?_⟩
  · intro hn
    have hh := congrArg C.val hn
    rw [map_sub,map_mul,map_mul,map_zero] at hh
    exact B.det hh
  intro i
  apply C.val.injective
  simp only [map_mul,map_add,show ∀ i, C.val.toRingHom (X i) = x i from hx,
    show ∀ i, C.val.toRingHom (Y i) = y i from hy]
  exact B.rel i

theorem cross_lift (ht : ∀ i, (T i).val = t i) (hd : crossField k t ≤ E) :
    crossField E T ≤ ⊥ := by
  refine adjoin_le_iff.mpr ?_
  rintro z ⟨i,rfl⟩
  refine in_bot (hd (subset_adjoin k _ (Set.mem_range_self i))) ?_
  change C.val (normalized T i) = normalized t i
  rw [← normalized_image,show C.val ∘ T = t from funext ht]

theorem hamilton_lift (hx : ∀ i, (X i).val = x i) (h : Hamilton x) :
    Hamilton X := by
  have hv : ∀ i, C.val.toRingHom (X i) = x i := hx
  unfold Hamilton
  exact ⟨C.val.injective (by simpa only [map_sum,map_zero,hv] using h.1),
    C.val.injective (by simpa only [map_sum,map_zero,map_pow,hv] using h.2.1),
    C.val.injective (by simpa only [map_sum,map_zero,map_pow,hv] using h.2.2)⟩

end Septic.Parameters
