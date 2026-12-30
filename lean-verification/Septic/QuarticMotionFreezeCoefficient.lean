import Septic.QuarticMotionFreeze

/-! Записка 62. §9. Обнуление координат с нулевым показателем сохраняет коэффициент. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

theorem trace_coefficient (z : punctured) (F : boundedAlgebra) {d : TriIndex}
    (hd : d i = 0) : coeff d (taylorMap z F) = coeff d (taylorMap z (axisTrace i F)) := by
  have hn : ¬ Finsupp.single i 1 ≤ d := by
    intro he
    have hh := he i
    rw [Finsupp.single_eq_same,hd] at hh
    exact Nat.not_succ_le_zero _ hh
  conv_lhs => rw [trace_expansion i F]
  rw [map_add,map_mul,taylor_variable,map_add,X,coeff_monomial_mul,if_neg hn,add_zero]

theorem freeze_coefficient (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f z.val) (s : Set (Fin 3)) :
    ∃ G : boundedAlgebra, (∀ z, atPoint z G = f (freeze s z.val)) ∧
      ∀ (z : punctured) (d : TriIndex), (∀ i ∈ s, d i = 0) →
        coeff d (taylorMap z F) = coeff d (taylorMap z G) := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    refine ⟨F,fun z => ?_,fun _ _ _ => rfl⟩
    rw [he]
    congr 1
    ext i
    simp [freeze]
  | @insert i t _ _ ih =>
    obtain ⟨G,hg,hd⟩ := ih
    refine ⟨axisTrace i G,trace_freeze hc hg i,fun z d h => ?_⟩
    exact (hd z d (fun j hj => h j (mem_insert_of_mem _ hj))).trans
      (trace_coefficient z G (h i (mem_insert _ _)))

end Septic.QuarticMotion
