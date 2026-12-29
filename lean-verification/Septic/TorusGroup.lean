import Septic.TorusExtension

/-! Записка 57. §2. Определение всей группы Галуа по знакам образующих. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

abbrev Signs (n : ℕ) := Multiplicative (Bits n)

theorem agree (ht : generated k y = ⊤) {σ τ : Ω ≃ₐ[k] Ω}
    (h : ∀ i, σ (y i) = τ (y i)) : σ = τ := by
  let j := (generated k y).val
  have he : σ.toAlgHom.comp j = τ.toAlgHom.comp j := by
    apply adjoin_algHom_ext k
    rintro z ⟨i,rfl⟩
    exact h i
  exact AlgEquiv.ext fun a => DFunLike.congr_fun he (⟨a,by rw [ht];trivial⟩ : generated k y)

theorem signs_of_square {u v : Ω} (h : u^2 = v^2) : ∃ b, u = signed b v := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨0,by simp [signed,h]⟩
  exact ⟨1,by simp [signed,h]⟩

theorem signs_group [CharZero Ω] (ht : generated k y = ⊤) (hn : ∀ i, y i ≠ 0)
    (hs : ∀ i, y i ^ 2 ∈ Set.range (algebraMap k Ω))
    (hr : ∀ a : Bits n, ∃ σ : Ω ≃ₐ[k] Ω, ∀ i, σ (y i) = signed (a i) (y i)) :
    ∃ π : Signs n ≃* (Ω ≃ₐ[k] Ω), ∀ a i, π a (y i) = signed (a.toAdd i) (y i) := by
  choose f hf using hr
  let p : Signs n →* (Ω ≃ₐ[k] Ω) := {
    toFun := fun a => f a.toAdd
    map_one' := agree ht fun i => by rw [hf];simp [signed]
    map_mul' := by
      intro a b
      apply agree ht
      intro i
      rw [hf,AlgEquiv.mul_apply,hf]
      change signed ((a.toAdd + b.toAdd) i) (y i) =
        (f a.toAdd).toRingEquiv.toRingHom (signed (b.toAdd i) (y i))
      rw [signed_map,Pi.add_apply,add_comm,signed_add]
      exact congrArg (signed _) (hf _ i).symm }
  have hi : Function.Injective p := by
    intro a b he
    apply Multiplicative.toAdd.injective
    funext i
    apply signed_injective _ (hn i)
    exact (hf a.toAdd i).symm.trans ((congrArg (fun σ : Ω ≃ₐ[k] Ω => σ (y i)) he).trans (hf _ i))
  have hu : Function.Surjective p := by
    intro σ
    have hh (i : Fin n) : ∃ b, σ (y i) = signed b (y i) := by
      obtain ⟨u,hu⟩ := hs i
      apply signs_of_square
      rw [← map_pow,← hu,σ.commutes]
    choose b hb using hh
    exact ⟨Multiplicative.ofAdd b,agree ht fun i => (hf b i).trans (hb i).symm⟩
  exact ⟨MulEquiv.ofBijective p ⟨hi,hu⟩,fun a => hf a.toAdd⟩

theorem radical_group [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i) :
    let F := generated k x
    let L := radicals k x y
    ∃ π : Signs n ≃* (L ≃ₐ[F] L), ∀ a i, π a (inside F y i) = signed (a.toAdd i) (inside F y i) := by
  intro F L
  exact signs_group (inside_top F y) (fun i h => radical_ne hi hy i (congrArg Subtype.val h))
    (fun i => ⟨inside k x i,Subtype.ext (hy i).symm⟩) (realize hi hy)

end Septic.Torus
