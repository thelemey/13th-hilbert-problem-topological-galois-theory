import Septic.MotionsCutBasis
import Septic.RestrictGalois

/-! Записка 61. §6. Действие на поле коэффициентов и конечная порождённость. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

theorem fixed_coeff_iff :
    (∀ s, P.map (ρ s).toRingEquiv.toRingHom = P) ↔
      ∀ s i, ρ s (P.coeff i) = P.coeff i := by
  constructor
  · intro h s i
    have hh := congrArg (fun q : E[X] => q.coeff i) (h s)
    simp only [coeff_map] at hh
    exact hh
  intro h s
  ext i
  rw [coeff_map]
  exact h s i

theorem generated_action
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P) :
    let D := adjoin L (Set.range P.coeff)
    ∃ τ : G →* (D ≃ₐ[k] D), (∀ s l, τ s (algebraMap L D l) = algebraMap L D (σ s l)) ∧
      ∀ s z, D.val (τ s z) = ρ s (D.val z) := by
  intro D
  have hs (s : G) : ∀ z ∈ D, ρ s z ∈ D := by
    intro z hz
    refine adjoin_induction L (p:=fun b _ => ρ s b ∈ D) ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      rw [fixed_coeff_iff.mp hf]
      exact subset_adjoin L _ (Set.mem_range_self i)
    · intro l
      rw [hρ]
      exact D.algebraMap_mem _
    · intro a b _ _ ha hb;rw [map_add];exact add_mem ha hb
    · intro a _ ha;rw [map_inv₀];exact inv_mem ha
    · intro a b _ _ ha hb;rw [map_mul];exact mul_mem ha hb
  exact ⟨restricted ρ (D.restrictScalars k) hs,
    fun s l => Subtype.ext (hρ s l),fun _ _ => rfl⟩

theorem generated_fg (hl : (⊤ : IntermediateField k L).FG)
    (hg : adjoin L (Set.range P.coeff) = ⊤) : (⊤ : IntermediateField k E).FG := by
  obtain ⟨s,hs,hh⟩ := fg_def.mp hl
  let e := IsScalarTower.toAlgHom k L E
  let T := e '' s ∪ Set.range P.coeff
  let D := adjoin k T
  have he (l : L) : algebraMap L E l ∈ D := by
    have h : algebraMap L E l ∈ (adjoin k s).map e := ⟨l,by rw [hh];trivial,rfl⟩
    rw [adjoin_map] at h
    exact adjoin.mono k _ _ Set.subset_union_left h
  refine fg_def.mpr ⟨T,(hs.image e).union (finite_coefficients P),eq_top_iff.mpr ?_⟩
  intro z _
  have hz : z ∈ adjoin L (Set.range P.coeff) := by rw [hg];trivial
  exact adjoin_induction L (p:=fun b _ => b ∈ D)
    (fun _ h => subset_adjoin k _ (Or.inr h)) he (fun _ _ _ _ => add_mem)
    (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hz

end Septic.Motions
