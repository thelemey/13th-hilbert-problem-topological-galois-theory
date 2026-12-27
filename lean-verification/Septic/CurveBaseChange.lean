import Septic.BaseChange
import Septic.LargeSymmetric

/-! Ограничение автоморфизмов композита и оценка индекса
через степень конечного расширения базы. -/
namespace Septic.Curve
open IntermediateField Module Equiv

variable {K E L M ι : Type} [Field K] [Field E] [Field L] [Field M]
    [Algebra K E] [Algebra K L] [Algebra K M] [Algebra E M] [IsScalarTower K E M]
    [FiniteDimensional K E] [FiniteDimensional K L] [IsGalois K L]

theorem index_bound {G : Type} [Group G] [Finite G] (j : L →ₐ[K] M)
    (gen : adjoin E (Set.range j) = ⊤)
    (α : (L ≃ₐ[K] L) ≃* G) :
    FiniteDimensional E M ∧ ∃ f : (M ≃ₐ[E] M) →* G,
      Function.Injective f ∧ f.range.index ≤ finrank K E := by
  obtain ⟨r,hi,_⟩ := composite_restriction j gen
  letI : IsGalois E M := composite_galois j gen
  letI : Finite (M ≃ₐ[E] M) := Finite.of_injective r hi
  letI := IsGalois.finiteDimensional_of_finite E M
  letI := FiniteDimensional.trans K E M
  let f := α.toMonoidHom.comp r
  have hf : Function.Injective f := α.injective.comp hi
  refine ⟨inferInstance,f,hf,?_⟩
  have he := f.range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv,← Nat.card_congr α.toEquiv,
    IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank] at he
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := E) (M := M))
  rw [he,finrank_mul_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) j.injective

theorem large_base_change [Fintype ι] [DecidableEq ι] (E : Type) [Field E]
    [Algebra K E] [FiniteDimensional K E] (α : (L ≃ₐ[K] L) ≃* Perm ι)
    (h₇ : 7 ≤ Fintype.card ι) (hd : (finrank K E).factorial + 1 < Fintype.card ι) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra E D), FiniteDimensional E D ∧
      ∃ β : A7 →* (D ≃ₐ[E] D), Function.Injective β := by
  let Ω := AlgebraicClosure E
  let u : L →ₐ[K] Ω := IsAlgClosed.lift
  let D := adjoin E (Set.range u)
  let j : L →ₐ[K] D := u.codRestrict (D.restrictScalars K).toSubalgebra
    (fun z => subset_adjoin E (Set.range u) (Set.mem_range_self z))
  have hg : adjoin E (Set.range j) = ⊤ := by
    apply IntermediateField.map_injective D.val
    rw [adjoin_map,← Set.range_comp]
    change D = (⊤ : IntermediateField E D).map D.val
    ext z
    constructor
    · exact fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩
    · rintro ⟨y,_,rfl⟩
      exact y.property
  obtain ⟨hf,f,hi,hl⟩ := index_bound j hg α
  obtain ⟨v,hv⟩ := a7_embedding f.range h₇ ((Nat.add_le_add_right
    (Nat.factorial_le hl) 1).trans_lt hd)
  let e := (MonoidHom.ofInjective hi).symm
  exact ⟨D,inferInstance,inferInstance,hf,e.toMonoidHom.comp v,e.injective.comp hv⟩

end Septic.Curve
