import Septic.QuadraticGlobal
import Septic.ArrowLift
import Septic.OneVariableSlice

/-! Записка 51. Переход к полю кривой с сохранением произвольной дроби степени два. -/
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

namespace DegreeTwo
variable (Q : DegreeTwo k)

theorem lift_matches (H : (Q.map (algebraMap k M)).Matches x t)
    (hx : ∀ i, (X i).val = x i) (ht : ∀ i, (T i).val = t i) :
    ((Q.map (algebraMap k E)).map (algebraMap E C)).Matches X T := by
  let R := (Q.map (algebraMap k E)).map (algebraMap E C)
  let A := Q.map (algebraMap k M)
  have he (z : k) : C.val (algebraMap E C (algebraMap k E z)) = algebraMap k M z := rfl
  have hh : ∀ i, C.val (X i) = x i := hx
  have hh' : ∀ i, C.val (T i) = t i := ht
  have hd (i) : C.val (R.den (X i)) = A.den (x i) := by
    simp only [den,R,A,map,map_add,map_mul,map_pow,he,hh]
  have hn (i) : C.val (R.num (X i)) = A.num (x i) := by
    simp only [num,R,A,map,map_add,map_mul,map_pow,he,hh]
  refine ⟨fun i hz => H.1 i ?_,fun i => ?_,fun i j he' => H.2.2 ?_⟩
  · exact (hd i).symm.trans ((congrArg C.val hz).trans (map_zero _))
  · apply (show Function.Injective C.val from C.val.injective)
    change C.val (R.den (X i)*(T i)^2) = C.val (R.num (X i))
    rw [map_mul,map_pow,hh',hd,hn]
    exact H.2.1 _
  simpa only [map_pow,hh'] using congrArg C.val he'

theorem algebraic [CharZero M] [IsAlgClosed M] (H : (Q.map (algebraMap k M)).Matches x t)
    (ht : crossField k t ≤ ⊥) (hh : Hamilton x) (hp : ∏ i, x i = -1) (i : Label) :
    IsAlgebraic k (x i) := by
  by_contra hn
  obtain ⟨E,hE,hu,he⟩ := one_variable (k:=k) hn
  let R := Set.range x ∪ Set.range t
  let L := adjoin E R
  let X : Label → L := fun j => ⟨x j,subset_adjoin E R (Or.inl (Set.mem_range_self j))⟩
  let T : Label → L := fun j => ⟨t j,subset_adjoin E R (Or.inr (Set.mem_range_self j))⟩
  have hL : CurveField E L := by
    refine ⟨top_fg (fg_adjoin_of_finite ((Set.finite_range x).union (Set.finite_range t))),
      le_antisymm ((trdeg_le_of_injective L.val L.val.injective).trans he.le)
        (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
    intro hz
    letI : Algebra.IsAlgebraic E L := trdeg_eq_zero_iff.mp hz
    exact hu ((Algebra.IsAlgebraic.isAlgebraic (X i)).algHom L.val)
  have H' := lift_matches (C:=L) (X:=X) (T:=T) Q H (fun _ => rfl) (fun _ => rfl)
  have hp' : ∏ j, X j = -1 := by
    apply L.val.injective
    rw [map_prod,map_neg,map_one]
    exact hp
  have ht' := cross_lift (T:=T) (fun _ => rfl) (ht.trans (bot_le : (⊥ : IntermediateField k M) ≤ E))
  have hh' := hamilton_lift (X:=X) (fun _ => rfl) hh
  exact hu ((constant (Q.map (algebraMap k E)) H' hL ht' hh' hp' i).algHom L.val)

end DegreeTwo

end Septic.Parameters
