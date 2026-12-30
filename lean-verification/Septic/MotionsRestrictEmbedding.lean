import Septic.MotionsExtendConstantEmbedding

/-! Записка 61. §6. Ограничение продолженного вложения на поле точки после расширения базы. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {B N Ω I : Type} [Field B] [Field N] [Field Ω] [Algebra B N] [Algebra B Ω]
    [Algebra N Ω] [IsScalarTower B N Ω]

noncomputable def innerPoint (B : Type) [Field B] [Algebra B Ω]
    (x : I → Ω) (i : I) : adjoin B (Set.range x) :=
  ⟨x i,subset_adjoin B _ (Set.mem_range_self i)⟩

theorem restrict_embedding (S : Set Ω) (v : I → N) (f : N →ₐ[B] Ω)
    (T : IntermediateField N Ω) (g : T →+* Ω)
    (hg : ∀ a : N, g (algebraMap N T a) = f a)
    (hs : ∀ b ∈ S, ∃ t : T, t.val = b ∧ g t = b) :
    let L := adjoin B S
    let x := algebraMap N Ω ∘ v
    ∃ r : adjoin L (Set.range x) →ₐ[L] Ω, r ∘ innerPoint L x = f ∘ v := by
  intro L x
  let R := T.restrictScalars B
  have hl : L ≤ R := adjoin_le_iff.mpr (by
    intro b hb
    obtain ⟨t,rfl,_⟩ := hs b hb
    exact t.property)
  let a : R →ₐ[B] Ω := ⟨g,fun b => by
    change g (algebraMap B T b) = _
    rw [IsScalarTower.algebraMap_apply B N T,hg,f.commutes]⟩
  have ha : a.comp (inclusion hl) = L.val := by
    apply adjoin_algHom_ext
    intro b hb
    obtain ⟨t,rfl,ht⟩ := hs b hb
    exact ht
  let U := adjoin L (Set.range x)
  have hu : U.restrictScalars B ≤ R := by
    unfold U
    rw [restrictScalars_adjoin_eq_sup]
    refine sup_le hl (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact T.algebraMap_mem (v i)
  let b := a.comp (inclusion hu)
  let r : U →ₐ[L] Ω := ⟨b.toRingHom,fun l => DFunLike.congr_fun ha l⟩
  exact ⟨r,funext fun i => hg (v i)⟩

end Septic.Motions
