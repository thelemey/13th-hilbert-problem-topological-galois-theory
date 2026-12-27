import Septic.Constants
import Septic.OneStep

/-! Записка 39, §5 и записка 42, §§1–2. Первые интегралы
в поле одного корня. -/
namespace Septic
open IntermediateField MulAction
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))

def NewConstant (E : Type) [Field E] [Algebra E M] (d : Derivation k M M) : Prop :=
  ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ d z = 0

def RootConstant (E : Type) [Field E] [Algebra E M] (d : Derivation k M M) (x : M) : Prop :=
  ∃ z ∈ E⟮x⟯, z ∉ (⊥ : IntermediateField E M) ∧ d z = 0

variable {δ : Derivation k E E} {d : Derivation k M M}

omit [IsScalarTower k E M] in
theorem constants_stable (hd : ExtendsDerivation δ d) (σ : M ≃ₐ[E] M)
    (z : M) (hz : z ∈ constants d) : σ z ∈ constants d := by
  rw [mem_constants, ← hd.commutes, (mem_constants _ _).mp hz, map_zero]

omit [IsScalarTower k E M] in
include ρ in
theorem newConstant_iff_root (hd : ExtendsDerivation δ d)
    {x : Label → M} (hρ : ∀ g i, ρ g (x i) = x (g • i))
    (hx : Function.Injective x) (i : Label) :
    NewConstant E d ↔ RootConstant E d (x i) := by
  constructor
  · rintro ⟨z,hne,hz⟩
    let D := constants d
    have hs (g : A7) : ∀ a ∈ D, ρ g a ∈ D := constants_stable hd (ρ g)
    have hf := faithful_of_moved ρ D hs (show z ∈ D from hz) hne
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨g,hg⟩ := moveLabel i j
    have hn : g ∉ stabilizer A7 i := fun hm => hj (hg.symm.trans (mem_stabilizer_iff.mp hm))
    obtain ⟨a,ha,hfix,hmove⟩ :=
      subfield_witness ρ.toMonoidHom D hs hf (stabilizer A7 i) hn
    letI := Finite.of_equiv A7 ρ.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E M
    refine ⟨a,?_,?_,ha⟩
    · rw [← IsGalois.fixedField_fixingSubgroup E⟮x i⟯, fixing_simple, mem_fixedField_iff]
      intro σ
      obtain ⟨b,rfl⟩ := ρ.surjective σ
      intro hb
      exact hfix b (mem_stabilizer_iff.mpr (hx ((hρ b i).symm.trans hb)))
    · intro he
      obtain ⟨b,rfl⟩ := mem_bot.mp he
      exact hmove ((ρ g).commutes b)
  · rintro ⟨z,_,hn,hz⟩
    exact ⟨z,hn,hz⟩

variable [CharZero E] [CharZero M]

theorem compression_iff_first_integral (ht : Algebra.trdeg k E = 3) :
    HasCompression k ρ ↔ ∃ (δ : Derivation k E E) (d : Derivation k M M),
      δ ≠ 0 ∧ ExtendsDerivation δ d ∧ NewConstant E d := by
  constructor
  · intro hc
    obtain ⟨F,hF,z,hne,hz⟩ := (compression_iff_small ρ).mp hc
    obtain ⟨δ,hδ,hkill⟩ := exists_direction F (hF.trans_eq ht.symm)
    obtain ⟨d,hd,_⟩ := unique_extension (M := M) δ
    refine ⟨δ,d,hδ,hd,z,hne,kills_algebraic (E := F) d ?_ hz⟩
    intro a
    rw [IsScalarTower.algebraMap_apply F E M, hd _, hkill (algebraMap F E a) a.property, map_zero]
  · rintro ⟨δ,d,hδ,hd,z,hne,hz⟩
    have he := trdeg_add_eq k E (A := M)
    rw [trdeg_eq_zero (R := E), add_zero, ht] at he
    have hs (g : A7) : ∀ a ∈ constants d, ρ g a ∈ constants d :=
      constants_stable hd (ρ g)
    exact ⟨constants d,trdeg_constants d (hd.ne_zero hδ) he.symm,hs,
      faithful_of_moved ρ (constants d) hs (show z ∈ constants d from hz) hne⟩

theorem compression_iff_root_integral (ht : Algebra.trdeg k E = 3)
    {x : Label → M} (hρ : ∀ g i, ρ g (x i) = x (g • i))
    (hx : Function.Injective x) (i : Label) :
    HasCompression k ρ ↔ ∃ (δ : Derivation k E E) (d : Derivation k M M),
      δ ≠ 0 ∧ ExtendsDerivation δ d ∧ RootConstant E d (x i) := by
  rw [compression_iff_first_integral ρ ht]
  apply exists_congr
  intro δ
  apply exists_congr
  intro d
  exact and_congr_right (fun _ => and_congr_right
    (fun hd => newConstant_iff_root ρ hd hρ hx i))

end Septic
