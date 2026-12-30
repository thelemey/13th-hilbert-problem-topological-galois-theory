import Septic.TorusGenericTransform

/-! Записка 57. §5. Подстановка над полем коэффициентов сохраняет действие на корнях и отражает расщепление. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

open Polynomial
variable {K : IntermediateField k Ω} {L : IntermediateField K Ω}

theorem point_fixed [FiniteDimensional K L] [IsGalois K L] (a : L) :
    a.val ∈ K ↔ ∀ g : L ≃ₐ[K] L, g a = a := by
  constructor
  · intro h g
    exact g.commutes (⟨a.val,h⟩ : K)
  intro h
  have hh : a ∈ fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    (mem_fixedField_iff _ _).mpr fun g _ => h g
  rw [IsGalois.fixedField_top] at hh
  obtain ⟨b,hb⟩ := mem_bot.mp hh
  rw [← hb]
  exact b.property

theorem transform_field [CharZero Ω] (hk : unorderedField k x ≤ K) (hi : Function.Injective x)
    {t : Fin n → Ω} (ht : ∀ j, t j ∈ K) (hw : Function.Injective (transform x t)) :
    unorderedField k (transform x t) ≤ K ∧
      ∀ i, transform x t i ∈ K → x i ∈ K := by
  let L := generated K x
  let z := inside K x
  let c (j) : L := algebraMap K L (⟨t j,ht j⟩ : K)
  let w := transform z c
  have he : L.val.toRingHom ∘ w = transform x t := transform_map _ z c
  obtain ⟨hd,hg,π,hπ⟩ := ordered_above hk hi
  have hf (g : L ≃ₐ[K] L) (i) : g (w i) = w (π g i) := by
    have hc (j) : g (c j) = c j := g.commutes _
    have hz : g (z i) = z (π g i) := hπ g i
    simp only [w,transform,map_sum,map_pow,map_mul,hc,hz]
  constructor
  · apply adjoin_le_iff.mpr
    rintro _ ⟨d,rfl⟩
    rw [← he,← points_map,coeff_map]
    exact (point_fixed _).mpr (fun g => points_invariant g.toRingEquiv.toRingHom (π g) (hf g) d)
  intro i hm
  rw [← he] at hm
  have hu := (point_fixed (K:=K) (w i)).mp hm
  apply (point_fixed (K:=K) (z i)).mpr
  intro g
  have hh : π g i = i := hw (by
    rw [← he,Function.comp_apply,Function.comp_apply,← hf,hu])
  exact (hπ g i).trans (congrArg z hh)

end Septic.Torus
