import Septic.NinetyStableGenerators

/-! Записка 52. Точность действия на малой модели и порождение большого поля после возврата констант. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical
variable {k P G : Type} [Field k] [Field P] [Algebra k P] [Group G]
    {τ : G →* (P ≃ₐ[k] P)}
variable {F : Type} [Field F] [Algebra F k] [Algebra F P] [IsScalarTower F k P]
    {S : Set P}

theorem adjoin_restricted (F : Type) [Field F] [Algebra F k] [Algebra F P]
    [IsScalarTower F k P] (hs : ∀ g, ∀ x ∈ S, τ g x ∈ S)
    (he : adjoin k S = ⊤) (hi : Function.Injective τ) :
    let B := adjoin F S
    ∃ σ : G →* (B ≃ₐ[F] B), Function.Injective σ ∧
      ∀ g (a : B), (σ g a).val = τ g a := by
  intro B
  have hb (g : G) : B ≤ B.comap ((τ g).restrictScalars F).toAlgHom :=
    adjoin_le_iff.mpr (fun x hx => subset_adjoin F S (hs g x hx))
  let σ := restricted τ B (fun g _ hx => hb g hx)
  have hσ (g : G) (a : B) : (σ g a).val = τ g a := rfl
  refine ⟨σ,?_,hσ⟩
  intro g h hgh
  apply hi
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ adjoin k S := by rw [he]; trivial
  have hh (a : P) (ha : a ∈ S) : τ g a = τ h a := by
    let y : B := ⟨a,subset_adjoin F S ha⟩
    exact (hσ g y).symm.trans ((congrArg (fun z : B => z.val)
      (DFunLike.congr_fun hgh y)).trans (hσ h y))
  exact tensor_eq_on_adjoin (F:=k) (τ g).toAlgHom.toRingHom (τ h).toAlgHom.toRingHom
    (fun a => ((τ g).commutes a).trans ((τ h).commutes a).symm) (s:=S) hh ⟨x,hx⟩

omit [Algebra F k] [IsScalarTower F k P] in
theorem generate_over_smaller (B : IntermediateField F P)
    (hb : S ⊆ B) (he : adjoin k S = ⊤) : adjoin B (Set.range (algebraMap k P)) = ⊤ := by
  let D := adjoin B (Set.range (algebraMap k P))
  apply top_le_iff.mp
  intro x _
  have hx : x ∈ adjoin k S := by rw [he]; trivial
  exact adjoin_induction k (p:=fun y _ => y ∈ D)
    (fun a ha => D.algebraMap_mem (⟨a,hb ha⟩ : B))
    (fun a => subset_adjoin B _ (Set.mem_range_self a))
    (fun _ _ _ _ h₁ h₂ => D.add_mem h₁ h₂) (fun _ _ h => D.inv_mem h)
    (fun _ _ _ _ h₁ h₂ => D.mul_mem h₁ h₂) hx

end Septic.Ninety
