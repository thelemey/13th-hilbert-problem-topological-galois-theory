import Septic.AmbientFixed
import Septic.GeometricAction

/-! Записка 60. §4. Степень по числу возможных сопряжённых в произвольном алгебраически замкнутом поле. -/
namespace Septic.Cost
open Descent Finset IntermediateField Module
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    [CharZero K] [CharZero M] [IsAlgClosed M]

theorem orbit_degree {ι B : Type} [Finite ι] [Fintype B] {t : ι → M}
    {P : (ι → M) → Prop} (f : Subtype P ↪ B) (h : ∀ σ : M ≃ₐ[K] M, P (σ ∘ t)) :
    0 < finrank K (adjoin K (Set.range t)) ∧
    finrank K (adjoin K (Set.range t)) ≤ Fintype.card B := by
  let D := adjoin K (Set.range t)
  let A := algebraicClosure K M
  have ha (a) (ha : a ∈ Set.range t) : IsAlgebraic K a := by
    obtain ⟨j,rfl⟩ := ha
    by_contra hn
    obtain ⟨σ,hσ⟩ := many_conjugates (show Transcendental K (t j) from hn) (Fintype.card B+1)
    let g (i) := f ⟨σ i ∘ t,h (σ i)⟩
    have hg : Function.Injective g := fun i l hij =>
      hσ (congrFun (congrArg Subtype.val (f.injective hij)) j)
    have hh := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at hh
    omega
  letI : FiniteDimensional K D := finiteDimensional_adjoin (S:=Set.range t)
    fun a h => (ha a h).isIntegral
  have hd : D ≤ A := adjoin_le_iff.mpr fun a h => mem_algebraicClosure_iff.mpr (ha a h)
  letI : Algebra D A := (inclusion hd).toAlgebra
  letI : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : NoZeroSMulDivisors K A := by
    constructor
    intro a b hh
    rw [Algebra.smul_def] at hh
    exact (mul_eq_zero.mp hh).imp (fun h => (map_eq_zero_iff _ (algebraMap K A).injective).mp h) id
  letI : IsAlgClosed A := (IsAlgClosed.algebraicClosure_eq_bot_iff A M).mp
    (algebraicClosure.algebraicClosure_eq_bot K M)
  letI : IsAlgClosure K A := ⟨inferInstance,inferInstance⟩
  have lift (φ : D →ₐ[K] A) : ∃ σ : M ≃ₐ[K] M, ∀ b : D, σ b.val = (φ b).val := by
    let ψ := AlgEquiv.ofBijective (φ.liftNormal A) (AlgHom.normal_bijective K A A _)
    obtain ⟨σ,hσ⟩ := ambient_extension A.val ψ
    exact ⟨σ,fun b => (hσ (inclusion hd b)).trans (congrArg A.val (φ.liftNormal_commutes A b))⟩
  choose σ hσ using lift
  let g (φ : D →ₐ[K] A) := f ⟨σ φ ∘ t,h (σ φ)⟩
  have hg : Function.Injective g := by
    intro φ ψ he
    have heq : σ φ ∘ t = σ ψ ∘ t := congrArg Subtype.val (f.injective he)
    apply adjoin_algHom_ext K
    rintro a ⟨i,rfl⟩
    let b : D := ⟨t i,subset_adjoin K _ (Set.mem_range_self i)⟩
    exact Subtype.ext ((hσ φ b).symm.trans ((congrFun heq i).trans (hσ ψ b)))
  refine ⟨finrank_pos,?_⟩
  rw [← AlgHom.card K D A]
  exact Fintype.card_le_of_injective _ hg

end Septic.Cost
