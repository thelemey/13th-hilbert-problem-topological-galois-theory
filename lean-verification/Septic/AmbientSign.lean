import Septic.SpeedDescent
import Septic.SpeedDiagram
import Septic.InvolutionValues

/-! Записка 48. Достаточно построить нормированную семёрку в
алгебраическом замыкании. Произвольный общий множитель квадратов
не меняет условия на прямую в поле корня. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k E M A Ω : Type} [Field k] [Field E] [Field M] [Field Ω] [Field A]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    [Algebra k M] [Algebra E M] [IsScalarTower k E M] [Algebra E A]
    [CharZero E] [CharZero Ω] [Algebra.IsAlgebraic E Ω]

def extendSlots (j : M →ₐ[E] Ω) (σ : Label ↪ (A →ₐ[E] M)) : Label ↪ (A →ₐ[E] Ω) where
  toFun i := j.comp (σ i)
  inj' := by
    intro i l h
    exact σ.injective (AlgHom.ext fun a => j.injective (DFunLike.congr_fun h a))

omit [CharZero Ω] [Algebra.IsAlgebraic E Ω] in
theorem sign_restrict [Algebra k A] [IsScalarTower k E A] [Algebra.IsAlgebraic E A]
    (j : M →ₐ[E] Ω) (σ : Label ↪ (A →ₐ[E] M)) {z : A}
    (h : SignCondition k (extendSlots j σ) z) : SignCondition k σ z := by
  obtain ⟨hz,hi,hr,hf,hh⟩ := h
  refine ⟨hz,fun _ _ he => hi (congrArg j he),?_,hf,hh⟩
  rw [← crossRank_map (j.restrictScalars k)]
  exact hr

theorem sign_ambient [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M}
    (hp : PermutesSeven π x) (hi : Function.Injective x) (ht : Algebra.trdeg k E = 3)
    (j : M →ₐ[E] Ω) {z v : Label → Ω} {r : Ω}
    (hd : InvolutionValues k E (j ∘ x) z) (hi' : Function.Injective z)
    (hr : crossRank k z = 3) (hf : FullLog k z)
    (hs : r ≠ 0) (he : ∀ i, v i^2 = r*z i) (hv : crossRank k v = 1) :
    SignWitness k E x := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨σ,hσ⟩ := slots_of_labels π hp hi 0
  have hw : slots (extendSlots j σ) (rootAt E (x 0)) = j ∘ x := by
    exact funext fun i => congrArg j (congrFun hσ i)
  obtain ⟨w,hu,hw'⟩ := hd.lift _ hw
  refine ⟨σ,w,hσ,hu,sign_restrict j σ ?_⟩
  have hn : w ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : Label) ≠ 1) (hi' (by rw [← hw'];simp [slots]))
  rw [← hw'] at hi' hr hf he
  exact sign_condition_of_root _ (degree_seven π hp hi 0) ht hn hi' hr hf hs he hv

end Septic
