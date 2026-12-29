import Septic.UltraGraph
import Septic.FixedFields

/-! Записка 51. Лемма 3 для двух постоянных замен и квадрата. Конечность самих семёрок. -/
namespace Septic.Parameters
open Finset Filter IntermediateField
open scoped Classical Septic.Ultra
variable {M ι : Type} [Field M] {U : Ultrafilter ι}
    {x y t : ι → Label → M} {u : Label → M}
open Quarter
variable {B C : Frame M}

def Solves (B C : Frame M) (u x : Label → M) : Prop :=
  Hamilton x ∧ (∏ i, x i = -1) ∧ ∃ y t : Label → M,
    GraphEq x y B.a B.b B.c B.e ∧
    GraphEq (fun i => (y i)^2) (fun i => (t i)^2) C.a C.b C.c C.e ∧
    ProjectivePair u t ∧ Function.Injective (fun i => (t i)^2)

theorem ultra_square (U : Ultrafilter ι) (x : ι → Label → M) :
    ultraTuple U (fun i j => (x i j)^2) = fun j => (ultraTuple U x j)^2 := by
  funext j
  unfold ultraTuple
  rw [← map_pow]
  rfl

theorem ultra_solves [CharZero M] [IsAlgClosed M] (U : Ultrafilter ι)
    (h : ∀ i, Solves B C u (x i)) (j : Label) : IsAlgebraic M (ultraTuple U x j) := by
  letI : IsAlgClosed (Septic.Ultra U M) := ultra_closed U M
  choose y t hb hc ht hi using fun i => (h i).2.2
  obtain ⟨A⟩ := ultra_arrow (B:=B) U hb
  obtain ⟨G⟩ := ultra_arrow (B:=C) (x:=fun i j => (y i j)^2) (y:=fun i j => (t i j)^2) U hc
  rw [ultra_square,ultra_square] at G
  have hn : Function.Injective (fun j => (ultraTuple U t j)^2) := by
    rw [← ultra_square]
    intro a b he
    by_contra hab
    exact (large_ne (U:=U) (fun i => (t i a)^2) (fun i => (t i b)^2)).mpr
      (Eventually.of_forall (fun i => (hi i).ne hab)) he
  let H : SquareData (⊥ : IntermediateField M (Septic.Ultra U M)) (ultraTuple U x)
      (ultraTuple U y) (ultraTuple U t) := ⟨A,G,hn⟩
  have he := H.algebraic (ultra_hamilton U fun i => (h i).1)
    (ultra_product U fun i => (h i).2.1) j
  rw [sup_eq_left.mpr (ultra_cross U ht)] at he
  by_contra hf
  exact (show Transcendental M (ultraTuple U x j) from hf).extendScalars
    (⊥ : IntermediateField M (Septic.Ultra U M)) he

theorem finite_squares [CharZero M] [IsAlgClosed M] (B C : Frame M) (u : Label → M) :
    {x | Solves B C u x}.Finite :=
  finite_test _ fun U => ultra_solves (x:=Subtype.val) (B:=B) (C:=C) (u:=u) U (fun s => s.property)

end Septic.Parameters
