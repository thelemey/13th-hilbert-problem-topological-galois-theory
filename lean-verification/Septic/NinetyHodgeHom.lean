import Septic.NinetyHodgePullback
import Septic.NinetyHodgeCovariant
import Septic.NinetyHodgeProfile

/-! Записка 52. §4. Ненулевой элемент Hom для самой половины в тензорных координатах. -/
namespace Septic.Ninety
open Finset Matrix Module IntermediateField Pic
open scoped Classical IntermediateField WithZero
namespace Hodge
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s : M} {z : Label → M}

open Equiv Equiv.Perm

def rows (u : k) : side u →ₗ[k] (Row → k) where
  toFun f j := f.val (axes j).1 (axes j).2.1 (axes j).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharZero k] {u : k}

theorem rows_synth (u : k) (x : Row → k) :
    rows u ⟨synth u x,⟨x,rfl⟩⟩ = x := funext (on_axes u x)

def translate (hu : u^2 = -7) (p : A7) (f : side u) : side u :=
  ⟨pull p.val⁻¹ f.val,by
    have hh := pull_side hu p.val⁻¹ f.property
    simpa [nextRoot,map_inv,mem_alternatingGroup.mp p.property] using hh⟩

theorem rows_translate (hu : u^2 = -7) (p : A7) (f : side u) :
    rows u (translate hu p f) = rows u f ᵥ* half hu p⁻¹ := by
  rcases f with ⟨f,x,rfl⟩
  rw [rows_synth]
  have hp := sends_even hu (mem_alternatingGroup.mp (p⁻¹).property)
  funext j
  change pull (p⁻¹).val (synth u x) (axes j).1 (axes j).2.1 (axes j).2.2 = _
  rw [hp.pull_synth,on_axes]
  rfl

theorem hom_nonzero [IsAlgClosed k] [CharZero M] (m₀ : Model l s z) (B : Layers l s)
    (φ : A7 ≃* (M ≃ₐ[k⟮s⟯] M)) :
    ∃ (u : k) (hu : u^2 = -7) (F : side u →ₗ[k] B.sections),
      F ≠ 0 ∧ ∀ (p : A7) (v : side u), φ p (F v).val = (F (translate hu p v)).val := by
  obtain ⟨u,hu,ht⟩ := choose_profile m₀ B φ
  let ρ := (half hu).comp φ.symm.toMonoidHom
  obtain ⟨_,A,j,hA,_,_,hn,hv⟩ := ten_covariant ρ m₀ (Fintype.card_fin 10) ht
  have hb : ∀ i, A.col j i ∈ B.sections := hv
  refine ⟨u,hu,(pair hb).comp (rows u),?_,?_⟩
  · intro he
    apply pair_ne hb hn
    apply LinearMap.ext
    intro x
    have hh := LinearMap.congr_fun he (⟨synth u x,⟨x,rfl⟩⟩ : side u)
    rwa [LinearMap.comp_apply,rows_synth,LinearMap.zero_apply] at hh
  intro p v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,pair_translate hb ρ (hA.1.member j),
    rows_translate]
  have he : ρ (φ p)⁻¹ = half hu p⁻¹ := by
    change half hu (φ.symm (φ p)⁻¹) = _
    rw [map_inv,MulEquiv.symm_apply_apply]
  rw [he]

end Hodge

end Septic.Ninety
