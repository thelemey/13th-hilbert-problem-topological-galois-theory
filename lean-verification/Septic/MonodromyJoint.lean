import Septic.MonodromyComposite
import Septic.MonodromyCenter

/-! Записка 53. Совместное действие двух групп. Композит с неподвижным полем и равенство из теоремы 5. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable  {Y : Type} [Field Y] [Algebra k Y] {τ : Γ →* (Y ≃ₐ[k] Y)}
    {j : Y →ₐ[k] X} {J H : Subgroup Γ}
variable {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}

variable {ρ}
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x))

def joint (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) : A7 × Γ →* (X ≃ₐ[k] X) where
  toFun p := σ p.2 * ρ p.1
  map_one' := by simp
  map_mul' := by
    rintro ⟨g,r⟩ ⟨g',r'⟩
    apply AlgEquiv.ext
    intro x
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,AlgEquiv.mul_apply,hc]

include hc

omit [Finite Γ] in
theorem joint_below (H : Subgroup Γ) :
    below (joint σ hc) (Subgroup.prod ⊤ H) = below ρ ⊤ ⊓ below σ H := by
  apply le_antisymm
  · have hh := (le_below (joint σ hc) (H:=Subgroup.prod ⊤ H)).mp le_rfl
    refine le_inf ((le_below ρ).mpr ?_) ((le_below σ).mpr ?_)
    · intro g _ x hx
      have he := hh (show (g,(1:Γ)) ∈ Subgroup.prod ⊤ H from ⟨trivial,H.one_mem⟩) x hx
      change σ 1 (ρ g x) = x at he
      rwa [map_one,AlgEquiv.one_apply] at he
    · intro g hg x hx
      have he := hh (show ((1:A7),g) ∈ Subgroup.prod ⊤ H from ⟨trivial,hg⟩) x hx
      change σ g (ρ 1 x) = x at he
      rwa [map_one,AlgEquiv.one_apply] at he
  · apply (le_below _).mpr
    rintro ⟨g,r⟩ hr x hx
    change σ r (ρ g x) = x
    rw [((le_below ρ (H:=⊤)).mp le_rfl (show g ∈ (⊤ : Subgroup A7) from trivial) x hx.1)]
    exact (le_below σ (H:=H)).mp le_rfl hr.2 x hx.2

theorem joint_composite (ha : C ≤ below ρ ⊤) :
    (below ρ ⊤ ⊓ below σ ⊤) ⊔ C = below ρ ⊤ ⊓ below σ (fixes σ C) := by
  have he : fixes (joint σ hc) C = Subgroup.prod ⊤ (fixes σ C) := by
    ext p
    have hh (x : X) (hx : x ∈ C) : joint σ hc p x = σ p.2 x :=
      congrArg (σ p.2) ((le_below ρ).mp ha (show p.1 ∈ (⊤ : Subgroup A7) from trivial) x hx)
    exact ⟨fun h => ⟨trivial,fun x hx => (hh x hx).symm.trans (h x hx)⟩,
      fun h x hx => (hh x hx).trans (h.2 x hx)⟩
  have ht : Subgroup.prod (⊤ : Subgroup A7) (⊤ : Subgroup Γ) = ⊤ := by
    ext;exact iff_of_true ⟨trivial,trivial⟩ trivial
  rw [← joint_below σ hc,ht,← below_fixes,he,joint_below σ hc]

variable {σ}

theorem quotient_composite [IsGalois E C]
    (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hi : Function.Injective τ) (hj : ∀ g y, σ g (j y) = j (τ g y))
    (hf : ∀ g y, ρ g (j y) = j y) :
    (below ρ ⊤ ⊓ below σ ⊤) ⊔ E.map C.val =
      (below ρ ⊤ ⊓ below σ ⊤) ⊔ (below τ (fixes σ C)).map j := by
  have h₁ : E.map C.val ≤ below ρ ⊤ := by
    apply (le_below _).mpr
    rintro g _ _ ⟨x,hx,rfl⟩
    exact (hp g x).symm.trans (congrArg Subtype.val ((π g).commutes (⟨x,hx⟩ : E)))
  have h₂ : (below τ (fixes σ C)).map j ≤ below ρ ⊤ := by
    apply (le_below _).mpr
    rintro g _ _ ⟨x,_,rfl⟩
    exact hf _ _
  rw [joint_composite σ hc h₁,joint_composite σ hc h₂,fixes_quotient hp hc,
    fixes_map hj,fixes_below hi]

end Septic.Monodromy
