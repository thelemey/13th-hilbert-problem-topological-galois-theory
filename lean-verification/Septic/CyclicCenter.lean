import Septic.RestrictGalois
import Septic.Simple

/-! Записка 34, лемма 3. Сохранение точности действия A₇
при факторизации по конечной подгруппе централизатора. -/
namespace Septic.CyclicTarget
open IntermediateField Module
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {ρ : A7 →* (M ≃ₐ[k] M)} {Z : Subgroup (M ≃ₐ[k] M)}

theorem fixes_all [Finite Z] {a : M ≃ₐ[k] M}
    (h : ∀ x : fixedField Z, a x.val = x.val) : a ∈ Z := by
  let τ : M ≃ₐ[fixedField Z] M := AlgEquiv.ofRingEquiv (f:=a.toRingEquiv) h
  obtain ⟨z,hz⟩ := (FixedPoints.toAlgAutMulEquiv Z M).surjective τ
  have he : z.val = a := AlgEquiv.ext (fun x => DFunLike.congr_fun hz x)
  exact he ▸ z.property

theorem central_field [Finite Z] (hi : Function.Injective ρ)
    (hc : ∀ z ∈ Z, ∀ g, z * ρ g = ρ g * z) :
    ∃ π : A7 →* (fixedField Z ≃ₐ[k] fixedField Z), Function.Injective π ∧
      ∀ g (x : fixedField Z), (π g x).val = ρ g x.val := by
  have hs : ∀ g, ∀ x ∈ fixedField Z, ρ g x ∈ fixedField Z := by
    intro g x hx
    apply (mem_fixedField_iff _ _).mpr
    intro z hz
    exact (DFunLike.congr_fun (hc z hz g) x).trans
      (congrArg (ρ g) ((mem_fixedField_iff _ _).mp hx z hz))
  let π := restricted ρ (fixedField Z) hs
  refine ⟨π,?_,fun _ _ => rfl⟩
  apply (injective_iff_map_eq_one π).mpr
  intro g hg
  have hm : ρ g ∈ Z := fixes_all (fun x => congrArg Subtype.val (DFunLike.congr_fun hg x))
  have hz : g ∈ Subgroup.center A7 := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply hi
    rw [map_mul,map_mul,hc _ hm]
  rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hz
  exact hz

theorem cyclic_field (hi : Function.Injective ρ) (z : M ≃ₐ[k] M)
    (hf : IsOfFinOrder z) (hz : z ≠ 1) (hc : ∀ g, z * ρ g = ρ g * z) :
    ∃ D : IntermediateField k M, FiniteDimensional D M ∧ 2 ≤ finrank D M ∧
      ∃ π : A7 →* (D ≃ₐ[k] D), Function.Injective π ∧
        ∀ g (x : D), (π g x).val = ρ g x.val := by
  let Z := Subgroup.zpowers z
  letI : Finite Z := hf.finite_zpowers
  letI : FiniteDimensional (fixedField Z) M :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield Z M) M)
  letI : Fintype Z := Fintype.ofFinite Z
  have he : finrank (fixedField Z) M = Nat.card Z :=
    (FixedPoints.finrank_eq_card Z M).trans Nat.card_eq_fintype_card.symm
  refine ⟨fixedField Z,inferInstance,?_,central_field hi ?_⟩
  · rw [he]
    have hn : Z ≠ ⊥ := fun h =>
      hz (Subgroup.mem_bot.mp (h ▸ (show z ∈ Z from Subgroup.mem_zpowers z)))
    have hh := mt (Subgroup.card_le_one_iff_eq_bot (H:=Z)).mp hn
    omega
  · rintro _ ⟨n,rfl⟩ g
    exact (show Commute z (ρ g) from hc g).zpow_left n

end Septic.CyclicTarget
