import Septic.UltraFinite
import Septic.FixedArrow
import Septic.QuarterFrame

/-! Записка 51. Перенос постоянной и переменной матриц в ультрастепень. -/
namespace Septic.Parameters
open Finset Filter IntermediateField
open scoped Classical Septic.Ultra
variable {M ι : Type} [Field M] {U : Ultrafilter ι}
    {x y t : ι → Label → M} {u : Label → M}
open Quarter
variable {B C : Frame M}

theorem ultra_graph (U : Ultrafilter ι) {a b c d : ι → M}
    (h : ∀ i, GraphEq (x i) (y i) (a i) (b i) (c i) (d i)) :
    GraphEq (ultraTuple U x) (ultraTuple U y) (germMap U M a) (germMap U M b)
      (germMap U M c) (germMap U M d) := by
  intro j
  unfold ultraTuple
  simp only [← map_add,← map_mul]
  exact (large_eq _ _).mpr (Eventually.of_forall (fun i => h i j))

theorem ultra_pair (U : Ultrafilter ι) (h : ∀ i, ProjectivePair u (t i)) :
    ProjectivePair (algebraMap M (Septic.Ultra U M) ∘ u) (ultraTuple U t) := by
  choose a b c d hn he using h
  refine ⟨_,_,_,_,?_,ultra_graph (x:=fun _ => u) (y:=t) U he⟩
  rw [← map_mul,← map_mul,← map_sub]
  exact germ_nonzero.mpr (Eventually.of_forall hn)

theorem ultra_arrow (U : Ultrafilter ι) (h : ∀ i, GraphEq (x i) (y i) B.a B.b B.c B.e) :
    Nonempty (Arrow (⊥ : IntermediateField M (Septic.Ultra U M)) (ultraTuple U x)
      (ultraTuple U y)) := by
  let D := (⊥ : IntermediateField M (Septic.Ultra U M))
  exact ⟨_,_,_,_,D.algebraMap_mem B.a,D.algebraMap_mem B.b,D.algebraMap_mem B.c,
    D.algebraMap_mem B.e,B.determinant _,ultra_graph U (a:=fun _ => B.a) (b:=fun _ => B.b)
      (c:=fun _ => B.c) (d:=fun _ => B.e) h⟩

theorem ultra_cross (U : Ultrafilter ι) (h : ∀ i, ProjectivePair u (t i)) :
    crossField M (ultraTuple U t) ≤ ⊥ := by
  let j := algebraMap M (Septic.Ultra U M)
  unfold crossField
  rw [(ultra_pair U h).normalized_eq]
  refine adjoin_le_iff.mpr ?_
  rintro z ⟨i,rfl⟩
  exact mem_bot.mpr ⟨normalized u i,by
    simp only [normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]⟩

end Septic.Parameters
