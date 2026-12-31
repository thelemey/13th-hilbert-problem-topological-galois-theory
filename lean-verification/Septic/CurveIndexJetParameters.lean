import Septic.CurveIndexJetColumn
import Septic.MotionsShiftParameters

/-! Записка 04. §7, лемма 4. Независимость исключённого столбца над полем остальных параметров. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k E M J I : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [Fintype I] [Fintype J]
    {A : I × J → M} {b : J} {v : J → E}

theorem solved_independent (hu : Through A v) (hb : v b ≠ 0)
    (hr : #I ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))))
    (ha : AlgebraicIndependent E (offColumn A b)) :
    AlgebraicIndependent (adjoin k (Set.range (offColumn A b))) (fun i => A (i,b)) := by
  obtain ⟨s,hs⟩ := select_coordinates hr
  have hn (i) : s i ≠ b := by
    intro he
    have hh := hs.transcendental i
    simp only [Function.comp_apply,he,div_self hb] at hh
    exact hh isAlgebraic_one
  let t (i) : {j : J // j ≠ b} := ⟨s i,hn i⟩
  let c (p : I × {j : J // j ≠ b}) : k := if p.2 = t p.1 then -1 else 0
  have he : (fun i => aeval (algebraMap k E ∘ c) (solvedColumn I v b i)) =
      (fun j => v j / v b) ∘ s := by
    funext i
    rw [solvedColumn,map_neg,map_sum,sum_eq_single (t i)]
    · simp [c,t]
    · intro l _ hl
      simp [c,hl]
    · simp
  have hi := independent_at (solvedColumn I v b) c (by rw [he];exact hs) ha
  rwa [← show (fun i => A (i,b)) =
    (fun i => aeval (offColumn A b) (solvedColumn I v b i)) from funext ((solved_iff hb).mp hu)] at hi

theorem through_independent (hu : Through A v) (hb : v b ≠ 0)
    (hr : #I ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))))
    (ha : AlgebraicIndependent E (offColumn A b)) : AlgebraicIndependent k A := by
  have hh : AlgebraicIndependent k (Sum.elim (fun i => A (i,b)) (offColumn A b)) :=
    AlgebraicIndependent.sumElim_iff.mpr ⟨ha.restrictScalars (algebraMap k E).injective,
      algebraicIndependent_adjoin_iff.mp (solved_independent hu hb hr ha)⟩
  let f (z : I × J) : I ⊕ (I × {j : J // j ≠ b}) :=
    if h : z.2 = b then .inl z.1 else .inr (z.1,⟨z.2,h⟩)
  let r : I ⊕ (I × {j : J // j ≠ b}) → I × J :=
    Sum.elim (fun i => (i,b)) (fun p => (p.1,p.2.val))
  have he : Function.LeftInverse r f := by
    rintro ⟨i,j⟩
    by_cases h : j = b <;> simp [r,f,h]
  have hf : Sum.elim (fun i => A (i,b)) (offColumn A b) ∘ f = A := by
    funext z
    rcases z with ⟨i,j⟩
    by_cases h : j = b <;> simp [f,h,offColumn]
  rw [← hf]
  exact hh.comp f he.injective

end Septic.CurveIndex
