import Septic.ArnoldTrace
import Septic.ArnoldPerfect
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 01, §5. Один набор квадратных корней одновременно
тривиализует форму следа и сохраняет всю группу Галуа. -/
namespace Septic.Arnold
open Module LinearMap Algebra IntermediateField
open scoped TensorProduct
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [Normal K Ω] (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsGalois K L]

theorem trace_preserve (ρ : alternatingGroup (Fin 7) ≃* (L ≃ₐ[K] L))
    (V : Type) [Field V] [Algebra K V] [FiniteDimensional K V] :
    ∃ u : Fin (finrank K V) → Ω, (∀ i, u i ^ 2 ∈ Set.range (algebraMap K Ω)) ∧
      let E := IntermediateField.adjoin K (Set.range u)
      FiniteDimensional K E ∧ L ⊓ E = ⊥ ∧ IsGalois E (composite L E) ∧
      (∃ π : alternatingGroup (Fin 7) ≃* (composite L E ≃ₐ[E] composite L E),
        ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a)) ∧
      ∃ c : Basis (Fin (finrank K V)) E (E ⊗[K] V), ∀ i j,
        (traceForm K V).baseChange E (c i) (c j) = if i = j then 1 else 0 := by
  obtain ⟨b,a,ha,hb⟩ := diagonal_trace K V
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq
    (algebraMap K Ω (a i)) (by decide : 0 < 2)
  have he (i) : u i ^ 2 ∈ Set.range (algebraMap K Ω) := ⟨a i,(hu i).symm⟩
  have hr : ∀ v ∈ Set.range u, Radical K v := by
    rintro _ ⟨i,rfl⟩
    exact square_radical (he i)
  obtain ⟨hf,hi,hg,hm⟩ := preserve L ρ (Set.finite_range u) hr
  let E := IntermediateField.adjoin K (Set.range u)
  let r : Fin (finrank K V) → E :=
    fun i => ⟨u i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  refine ⟨u,he,hf,hi,hg,hm,frame b a ha hb r ?_⟩
  intro i
  apply E.val.injective
  rw [map_pow]
  exact hu i

end Septic.Arnold
