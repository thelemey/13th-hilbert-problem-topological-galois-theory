import Septic.CostTensor
import Septic.TorusRank
import Septic.CurveSupport
import Septic.FiniteGeneration

/-! Записка 58. §2. Поле всех сопряжённых конечного набора над подполем определения. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k B M : Type} [Field k] [Field B] [Field M]
    [Algebra k B] [Algebra k M] [Algebra B M] [IsScalarTower k B M]

/-- Берём орбиту в самой компоненте. Согласованного действия на модели не требуется. -/
theorem small_orbit [Finite (M ≃ₐ[B] M)] {D : IntermediateField k B}
    {S : Set M} (hs : S.Finite) (ha : ∀ b ∈ S, IsAlgebraic D b) :
    ∃ U : IntermediateField k M, U.FG ∧ Algebra.trdeg k U ≤ Algebra.trdeg k D ∧
      S ⊆ U ∧ ∀ σ : M ≃ₐ[B] M, ∀ b ∈ U, σ b ∈ U := by
  let T := ⋃ σ : M ≃ₐ[B] M, σ '' S
  let V := algebraicClosure D M
  let U := adjoin k T
  have he : U ≤ V.restrictScalars k := by
    apply adjoin_le_iff.mpr
    intro b hb
    obtain ⟨σ,a,ha',rfl⟩ := Set.mem_iUnion.mp hb
    exact mem_algebraicClosure_iff.mpr ((ha a ha').algHom (σ.restrictScalars D).toAlgHom)
  refine ⟨U,fg_adjoin_of_finite (Set.finite_iUnion (fun σ => hs.image σ)),?_,?_,?_⟩
  · exact (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans_eq
      (trdeg_algebraic k D V)
  · intro a ha'
    exact subset_adjoin k T (Set.mem_iUnion.mpr ⟨1,a,ha',rfl⟩)
  intro σ b hb
  have hl : U ≤ U.comap (σ.restrictScalars k).toAlgHom := by
    apply adjoin_le_iff.mpr
    intro z hz
    obtain ⟨τ,a,ha',rfl⟩ := Set.mem_iUnion.mp hz
    exact subset_adjoin k T (Set.mem_iUnion.mpr ⟨σ*τ,a,ha',rfl⟩)
  exact hl hb

structure Component (B : Type) [Field B] [Algebra B M] (U : IntermediateField k M) : Prop where
  curve : CurveField k U
  stable : ∀ σ : M ≃ₐ[B] M, ∀ z ∈ U, σ z ∈ U
  faithful : ∀ σ : M ≃ₐ[B] M, (∀ z ∈ U, σ z = z) → σ = 1
  generates : adjoin B (U : Set M) = ⊤

theorem component [IsAlgClosed k] [Nontrivial (M ≃ₐ[B] M)]
    {U : IntermediateField k M} (hf : U.FG) (ht : Algebra.trdeg k U ≤ 1)
    (hs : ∀ σ : M ≃ₐ[B] M, ∀ b ∈ U, σ b ∈ U)
    (hg : adjoin B (U : Set M) = ⊤) : Component B U := by
  have hi (σ : M ≃ₐ[B] M) (h : ∀ z ∈ U, σ z = z) : σ = 1 := by
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ adjoin B (U : Set M) := by rw [hg];trivial
    change σ x = x
    induction hx using adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap a => exact σ.commutes a
    | add a b _ _ ha hb => rw [map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,ha,hb]
    | inv a _ ha => rw [map_inv₀,ha]
  refine ⟨⟨top_fg hf,ht.antisymm (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩,hs,hi,hg⟩
  intro hz
  letI : Algebra.IsAlgebraic k U := trdeg_eq_zero_iff.mp hz
  obtain ⟨σ,hσ⟩ := exists_ne (1 : M ≃ₐ[B] M)
  apply hσ
  apply hi
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic U]
  intro z hz'
  obtain ⟨a,rfl⟩ := mem_bot.mp hz'
  exact (σ.restrictScalars k).commutes a

end Septic.Price
