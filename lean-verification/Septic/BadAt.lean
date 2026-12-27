import Septic.NormalIndex
import Septic.TowerDirections
import Septic.InvariantLine

/-! Записка 42, §5. Направление с индексом шесть и согласованность
продолжений дифференцирований в квадрате полей. -/
namespace Septic
open Module IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M]
    [IsGalois E M] [FiniteDimensional E M] [CharZero E]
    {δ : Derivation k E E} {d : Derivation k M M}

def BadAt (δ : Derivation k E E) (A : IntermediateField E M) : Prop :=
  δ ≠ 0 ∧ ∃ (d : Derivation k M M) (h : ExtendsDerivation δ d), directionIndex h A = 6

theorem badAt_iff [IsScalarTower k E M] (h : ExtendsDerivation δ d)
    (A : IntermediateField E M) :
    BadAt δ A ↔ δ ≠ 0 ∧ directionIndex h A = 6 := by
  constructor
  · rintro ⟨hn,d',h',hs⟩
    have hh := (unique_extension (M := M) δ).unique h' h
    subst d'
    exact ⟨hn,hs⟩
  · exact fun ⟨hn,hs⟩ => ⟨hn,d,h,hs⟩

theorem badAt_scale (ρ : A7 ≃* (M ≃ₐ[E] M))
    {A : IntermediateField E M} (h : BadAt δ A) {a : E} (ha : a ≠ 0) : BadAt (a • δ) A := by
  obtain ⟨hδ,d,hd,hs⟩ := h
  refine ⟨smul_ne_zero ha hδ,_,hd.smul a,?_⟩
  exact (directionIndex_smul ρ hd A ha).trans hs

theorem badAt_scale_iff (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M) {a : E} (ha : a ≠ 0) : BadAt (a • δ) A ↔ BadAt δ A := by
  refine ⟨fun h => ?_,fun h => badAt_scale ρ h ha⟩
  simpa only [inv_smul_smul₀ ha] using badAt_scale ρ h (inv_ne_zero ha)

section Square
variable {F P : Type} [Field F] [Field P] [Algebra k F] [Algebra k P]
    [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower E F P] [IsScalarTower k E P]
    [IsScalarTower k M P] [CharZero M] [FiniteDimensional E F] [FiniteDimensional F P]
    {η : Derivation k F F} {D : Derivation k P P}

omit [IsGalois E M] [FiniteDimensional E M] in
theorem compatible_square (hm : ExtendsDerivation δ d)
    (hf : ExtendsDerivation δ η) (hv : ExtendsDerivation η D) :
    ExtendsDerivation d D := by
  letI := FiniteDimensional.trans E F P
  letI := FiniteDimensional.right E M P
  obtain ⟨D',hu,_⟩ := unique_extension (M := P) d
  have he := (unique_extension (M := P) δ).unique (hm.trans hu) (hf.trans hv)
  exact he ▸ hu

end Square
end Septic
