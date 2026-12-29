import Septic.GenericUltra
import Septic.HamiltonPoints

/-! Записка 51. Если в каждой ультрастепени все координаты остаются скалярами, то множество семёрок конечно. -/
namespace Septic.Parameters
open Finset Filter IntermediateField
open scoped Classical Septic.Ultra
variable {M ι : Type} [Field M] {U : Ultrafilter ι}
    {x y t : ι → Label → M} {u : Label → M}

theorem finite_test [IsAlgClosed M] (S : Set (Label → M))
    (h : ∀ U : Ultrafilter S, ∀ i, IsAlgebraic M (ultraTuple U Subtype.val i)) : S.Finite := by
  by_contra hn
  letI : Infinite S := Set.infinite_coe_iff.mpr hn
  let L := Filter.hyperfilter S
  have he (i) : ∃ a : M, algebraMap M (Septic.Ultra L M) a = ultraTuple L Subtype.val i := by
    apply mem_bot.mp
    rw [← eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure M (Septic.Ultra L M))]
    exact mem_algebraicClosure_iff.mpr (h L i)
  choose a ha using he
  have hv : ∀ᶠ z : S in (L : Filter S), ∀ i, z.val i = a i := by
    refine eventually_all.mpr fun i => ?_
    exact (large_eq (fun z : S => z.val i) (fun _ => a i)).mp (ha i).symm
  have hm : {z : S | z.val = a} ∈ L := hv.mono fun _ hz => funext hz
  have hf : {z : S | z.val = a}.Subsingleton := by
    intro z hz w hw
    exact Subtype.ext (Eq.trans hz (Eq.symm hw))
  exact hf.finite.notMem_hyperfilter hm

theorem ultra_hamilton (U : Ultrafilter ι) (h : ∀ i, Hamilton (x i)) :
    Hamilton (ultraTuple U x) := by
  have he (n : ℕ) (hn : ∀ i, ∑ j, (x i j)^n = 0) : ∑ j, (ultraTuple U x j)^n = 0 := by
    unfold ultraTuple
    simp only [← map_pow,← map_sum]
    rw [← map_zero (germMap U M)]
    exact (large_eq _ _).mpr (Eventually.of_forall (fun i => by simpa using hn i))
  refine ⟨?_,he 2 (fun i => (h i).2.1),he 3 (fun i => (h i).2.2)⟩
  simpa only [pow_one] using he 1 (fun i => by simpa only [pow_one] using (h i).1)

theorem ultra_product (U : Ultrafilter ι) (hp : ∀ i, ∏ j, x i j = -1) :
    ∏ j, ultraTuple U x j = -1 := by
  unfold ultraTuple
  rw [← map_prod,← map_one (germMap U M),← map_neg]
  exact (large_eq _ _).mpr (Eventually.of_forall (fun i => by simpa using hp i))

end Septic.Parameters
