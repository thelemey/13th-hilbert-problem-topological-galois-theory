import Septic.ArrowLift
import Septic.FixedGlobal

/-! Записка 51. Неподвижность корней над замкнутым полем коразмерности один. -/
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

theorem SquareData.lift (H : SquareData D x y t) (hd : D ≤ E) (hx : ∀ i, (X i).val = x i)
    (hy : ∀ i, (Y i).val = y i) (ht : ∀ i, (T i).val = t i) :
    Nonempty (SquareData (⊥ : IntermediateField E C) X Y T) := by
  obtain ⟨B⟩ := H.B.lift hd hx hy
  obtain ⟨G⟩ := H.C.lift (X:=fun i => (Y i)^2) (Y:=fun i => (T i)^2) hd
    (fun i => by simp [hy]) (fun i => by simp [ht])
  refine ⟨B,G,fun i j he => H.distinct ?_⟩
  have hh := congrArg C.val he
  simpa only [map_pow,show ∀ i, C.val (T i) = t i from ht] using hh

theorem SquareData.slice [CharZero M] [IsAlgClosed E] (H : SquareData D x y t)
    (hd : D ≤ E) (ht : crossField k t ≤ E) (he : Algebra.trdeg E M = 1)
    (hh : Hamilton x) (hp : ∏ i, x i = -1) (i : Label) : IsAlgebraic E (x i) := by
  by_contra hn
  let R := Set.range x ∪ Set.range y ∪ Set.range t
  let L := adjoin E R
  let X : Label → L := fun j => ⟨x j,subset_adjoin E R (Or.inl (Or.inl (Set.mem_range_self j)))⟩
  let Y : Label → L := fun j => ⟨y j,subset_adjoin E R (Or.inl (Or.inr (Set.mem_range_self j)))⟩
  let T : Label → L := fun j => ⟨t j,subset_adjoin E R (Or.inr (Set.mem_range_self j))⟩
  have hL : CurveField E L := by
    refine ⟨top_fg (fg_adjoin_of_finite (((Set.finite_range x).union
      (Set.finite_range y)).union (Set.finite_range t))),
      le_antisymm ((trdeg_le_of_injective L.val L.val.injective).trans he.le)
        (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
    intro hz
    letI : Algebra.IsAlgebraic E L := trdeg_eq_zero_iff.mp hz
    exact hn ((Algebra.IsAlgebraic.isAlgebraic (X i)).algHom L.val)
  obtain ⟨H'⟩ := H.lift (C:=L) (X:=X) (Y:=Y) (T:=T) hd (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hp' : ∏ j, X j = -1 := by
    apply L.val.injective
    rw [map_prod,map_neg,map_one]
    exact hp
  have ht' := cross_lift (T:=T) (fun _ => rfl) ht
  have hh' := hamilton_lift (X:=X) (fun _ => rfl) hh
  exact hn ((H'.constant hL le_rfl ht' hh' hp' i).algHom L.val)

end Septic.Parameters
