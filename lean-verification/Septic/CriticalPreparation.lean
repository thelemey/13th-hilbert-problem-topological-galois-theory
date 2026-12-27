import Septic.SectionSymmetry
import Septic.SectionBasis

/-! Записка 44, §9. Существование пары, при которой ранг
квадратичного образа не превосходит двух и группа сохраняется. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [Algebra F k] [IsScalarTower F k Ω] [IsAlgClosed F] [IsAlgClosed Ω]
    [CharZero k] [CharZero Ω] {a b c : Ω} {x : Label → Ω}

def CriticalPair (k : Type) [Field k] [Algebra k Ω] (x : Label → Ω) (p q : Ω) : Prop :=
  p-q ≠ 0 ∧ (∀ i, x i-q ≠ 0) ∧ PairAction k x p q ∧ crossRank k (criticalImage p q x) ≤ 2

omit [CharZero k] in
theorem move_critical_pair {v : Fin 4 → k} {p q t u : Ω}
    (hv : IsTranscendenceBasis F v) (hk : Algebra.trdeg F k = 4)
    (hb : AlgebraicIndependent (labelField F x) (algebraMap k Ω ∘ v))
    (ha : Algebra.trdeg (labelField F x) Ω ≤ 4)
    (hx : Function.Injective x) (r : PairAction F x p q)
    (hi : AlgebraicIndependent F (normalized x ∘ crossSlots))
    (hj : AlgebraicIndependent (labelField F x) ![u,t,q,p]) :
    ∃ p q : Ω, CriticalPair k x p q := by
  let A := labelField F x
  have hm (i : Label) : x i ∈ A := subset_adjoin F _ (Set.mem_range_self i)
  obtain ⟨hp,hq,ht,hu⟩ := separate_parameters hj
  have hn := moving_distinct hq
  have hd (i : Label) := second_pole hq (hm i)
  have hy := r.injective hx hn hd
  obtain ⟨f,hf,g,hg,h,hh,hi₁,hi₂,hi₃⟩ := critical_invariants hx hm hp hq hy hi
  have hl := invariantCross_le F hy
  obtain ⟨σ,hs,hc⟩ := section_basis hv hb ha ht hu (hl hf) (hl hg) (hl hh) hi₁
  have hr := section_symmetry r ht hu hy hf hg hh hi₂ hi₃ σ hs hc
  have hw := section_rank hk σ hy (hl hf) (hl hg) (hl hh) hc
  have he : σ ∘ criticalImage p q x = criticalImage (σ p) (σ q) x := by
    funext i
    simp only [Function.comp_apply,criticalImage,moving,map_pow,map_div₀,map_sub,hs]
  rw [he] at hw
  refine ⟨σ p,σ q,?_,fun i => ?_,hr,hw⟩
  · rw [← map_sub]
    exact (map_ne_zero_iff σ σ.injective).mpr hn
  · have hh' := (map_ne_zero_iff σ σ.injective).mpr (hd i)
    rwa [map_sub,hs] at hh'

theorem critical_pair_exists {v : Fin 4 → k} (hv : IsTranscendenceBasis F v)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : ∃ p q : Ω, CriticalPair k x p q := by
  have hk : Algebra.trdeg F k = 4 := by rw [← hv.cardinalMk_eq_trdeg]; simp
  have ha := labels_trdeg_bound hk hi hx ht
  have hb := independent_over_labels hi hx hv.1
  let z := algebraMap k Ω ∘ v
  have he : ![z 0,z 1,z 2,z 3] = z := by funext i; fin_cases i <;> rfl
  have hr := initial_pair_action hi hx ht (v 3) (v 2)
  have hw := (wedge_ne_iff_independent k _).mp (septic_theta_ne hi hx ht)
  apply move_critical_pair (t := z 1) (u := z 0) hv hk hb ha hx.inj hr.restrict
    (hw.restrictScalars (algebraMap F k).injective)
  rw [show ![z 0,z 1,algebraMap k Ω (v 2),algebraMap k Ω (v 3)] = z from he]
  exact hb

end Septic
