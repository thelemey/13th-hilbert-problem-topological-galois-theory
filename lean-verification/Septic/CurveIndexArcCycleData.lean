import Septic.CurveIndexArcSimpleRoots
import Septic.CurveIndexArcThreeCycle
import Septic.CurveIndexArcNoRat

/-! Записка 04. §2, лемма 3. Остаточные данные в центре тройного слияния. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : K[X]}
variable {t : F} {a : Fin 3 → F} {β : F ≃ₐ[K] F}

theorem cycle_data {z : F} (ht : β t = t) (hz : β z ≠ z) (he : β (β (β z)) = z)
    (hr : remCubic t z = 0) : ∃ a : Fin 3 → F, ResidualTriple t a ∧
      ∀ i, β (a i) = a (tailCycle i) := by
  have hh : β (β z) ≠ z := by
    intro h
    rw [h] at he
    exact hz he
  have hu : β (β z) ≠ β z := β.injective.ne hz
  have hm (r : F) (h : remCubic t r = 0) : remCubic t (β r) = 0 := by
    simpa [remCubic,map_ofNat,ht] using congrArg β h
  refine ⟨![z,β z,β (β z)],residual_of_distinct ?_ ?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hz,hh,hu,hz.symm,hh.symm,hu.symm]
  · intro i
    fin_cases i
    · exact hr
    · exact hm _ hr
    exact hm _ (hm _ hr)
  intro i
  have ht' : tailCycle i = ![1,2,0] i := by fin_cases i <;> decide
  rw [ht']
  fin_cases i <;> simp [he]

theorem residual_cycle (B : Type) [Field B] [CharZero B] [Algebra B[X] K]
    [IsFractionRing B[X] K] [CharZero K] (F : Type) [Field F] [Algebra K F] [IsAlgClosure K F] :
    ∃ (β : F ≃ₐ[K] F) (a : Fin 3 → F),
      ResidualTriple (algebraMap K F (algebraMap B[X] K X)) a ∧
      ∀ i, β (a i) = a (tailCycle i) := by
  obtain ⟨β,z,hz,he,hr⟩ := cubic_cycle F (rem_irreducible (F:=B) (K:=K)) (rem_degree _)
  rw [rem_aeval] at hr
  exact ⟨β,cycle_data (β.commutes _) hz he hr⟩

end Septic.CurveIndex
