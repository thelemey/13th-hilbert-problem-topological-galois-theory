import Septic.LabelField
import Septic.VandermondeSign

/-! Записка 39, §1. Спуск дискриминанта и распознавание группы Галуа
по чётности действия на порождающих корнях. -/
namespace Septic
open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {a b c : K} {x : Label → Ω}

theorem label_ext {σ τ : Ω ≃ₐ[K] Ω} (hgen : adjoin K (Set.range x) = ⊤)
    (hs : ∀ i, σ (x i) = τ (x i)) : σ = τ := by
  let v := (labelField K x).val
  have he : σ.toAlgHom.comp v = τ.toAlgHom.comp v := by
    apply adjoin_algHom_ext K
    rintro z ⟨i,rfl⟩
    exact hs i
  apply AlgEquiv.ext
  intro z
  exact DFunLike.congr_fun he (⟨z,by rw [show labelField K x = ⊤ from hgen]; trivial⟩ :
    labelField K x)

theorem map_delta_perm (σ : Ω ≃ₐ[K] Ω) (g : Equiv.Perm Label)
    (hm : ∀ i, σ (x i) = x (g i)) : σ (delta x) = delta (x ∘ g) := by
  let φ := σ.toAlgHom.toRingHom
  have he : φ ∘ x = x ∘ g := funext hm
  exact (map_delta φ x).trans (congrArg delta he)

theorem delta_label (K : Type) [Field K] [Algebra K Ω] (x : Label → Ω) :
    (delta (labelIn K x) : labelField K x).val = delta x :=
  map_delta (labelField K x).val.toRingHom (labelIn K x)

variable (hx : RootLabels (algebraMap K Ω a) (algebraMap K Ω b) (algebraMap K Ω c) x)
include hx

theorem discriminant_in_base [FiniteDimensional K Ω] [IsGalois K Ω] :
    rootDiscriminant x ∈ Set.range (algebraMap K Ω) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨g,hg⟩ := perm_of_roots hx σ ⟨σ.commutes a,σ.commutes b,σ.commutes c⟩
  rw [← delta_sq,map_pow,map_delta_perm σ g hg,delta_sq,delta_sq,discriminant_invariant]

theorem discriminant_descends [IsAlgClosed Ω] [CharZero K] :
    rootDiscriminant x ∈ Set.range (algebraMap K Ω) := by
  letI := (label_galois hx).1
  letI := (label_galois hx).2
  obtain ⟨d,hd⟩ := discriminant_in_base hx.lift_K
  refine ⟨d,?_⟩
  have he := congrArg (labelField K x).val hd
  rw [AlgHom.commutes,← delta_sq,map_pow] at he
  exact he.trans ((congrArg (· ^ 2) (delta_label K x)).trans (delta_sq x))

theorem signed_action [CharZero Ω] (hgen : adjoin K (Set.range x) = ⊤)
    (hr : Realizes K x) (hd : delta x ∈ Set.range (algebraMap K Ω)) :
    ∃ ρ : A7 ≃* (Ω ≃ₐ[K] Ω), ∀ g i, ρ g (x i) = x (g • i) := by
  choose σ hσ using hr
  let φ : A7 →* (Ω ≃ₐ[K] Ω) := {
    toFun := σ
    map_one' := label_ext hgen (fun i => (hσ 1 i).trans (congrArg x (one_smul A7 i)))
    map_mul' := fun g h => label_ext hgen fun i => by
      change σ (g*h) (x i) = σ g (σ h (x i))
      rw [hσ,hσ,hσ,mul_smul] }
  have hi : Function.Injective φ := by
    intro g h he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hx.inj ((hσ g i).symm.trans ((DFunLike.congr_fun
      (show σ g = σ h from he) (x i)).trans (hσ h i)))
  have hs : Function.Surjective φ := by
    intro τ
    obtain ⟨p,hp⟩ := perm_of_roots hx τ ⟨τ.commutes a,τ.commutes b,τ.commutes c⟩
    have he : p ∈ A7 := by
      apply (delta_fixed_iff hx.inj p).mp
      rw [← map_delta_perm τ p hp]
      obtain ⟨d,hd⟩ := hd
      rw [← hd,τ.commutes]
    exact ⟨⟨p,he⟩,label_ext hgen fun i => (hσ ⟨p,he⟩ i).trans (hp i).symm⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hi,hs⟩,hσ⟩

end Septic
