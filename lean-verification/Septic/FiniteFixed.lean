import Septic.UltraGraph
import Septic.QuadraticSlice

/-! Записка 51. Лемма 3 для произвольной дроби степени два и заданной правой конфигурации. -/
namespace Septic.Parameters
open Finset Filter IntermediateField
open scoped Classical Septic.Ultra
variable {M ι : Type} [Field M] {U : Ultrafilter ι}
    {x y t : ι → Label → M} {u : Label → M}

namespace DegreeTwo
variable (Q : DegreeTwo M)

theorem ultra_matches (U : Ultrafilter ι) (h : ∀ i, Q.Matches (x i) (t i)) :
    (Q.map (algebraMap M (Septic.Ultra U M))).Matches (ultraTuple U x) (ultraTuple U t) := by
  let R := Q.map (algebraMap M (Septic.Ultra U M))
  have hd (j) : R.den (ultraTuple U x j) = germMap U M (fun i => Q.den (x i j)) := by
    simp only [den,R,map,ultraTuple,Septic.Ultra.scalar,← map_add,← map_mul,← map_pow]
    rfl
  have hn (j) : R.num (ultraTuple U x j) = germMap U M (fun i => Q.num (x i j)) := by
    simp only [num,R,map,ultraTuple,Septic.Ultra.scalar,← map_add,← map_mul,← map_pow]
    rfl
  refine ⟨fun j => ?_,fun j => ?_,fun a b he => ?_⟩
  · rw [hd]
    exact germ_nonzero.mpr (Eventually.of_forall fun i => (h i).1 j)
  · rw [hd,hn,ultraTuple,← map_pow,← map_mul]
    exact (large_eq _ _).mpr (Eventually.of_forall fun i => (h i).2.1 j)
  by_contra hab
  simp only [ultraTuple,← map_pow] at he
  exact (large_ne (U:=U) (fun i => (t i a)^2) (fun i => (t i b)^2)).mpr
    (Eventually.of_forall fun i => (h i).2.2.ne hab) he

def solutions (u : Label → M) : Set (Label → M) :=
  {z | Hamilton z ∧ (∏ i, z i = -1) ∧ ∃ w, ProjectivePair u w ∧ Q.Matches z w}

theorem finite [CharZero M] [IsAlgClosed M] (u : Label → M) : (Q.solutions u).Finite := by
  apply finite_test
  intro L j
  letI : IsAlgClosed (Septic.Ultra L M) := ultra_closed L M
  choose t ht hh using fun s : Q.solutions u => s.property.2.2
  exact algebraic Q (ultra_matches Q L (x:=Subtype.val) (t:=t) hh) (ultra_cross L ht)
    (ultra_hamilton L fun s => s.property.1) (ultra_product L fun s => s.property.2.1) j

end DegreeTwo

end Septic.Parameters
