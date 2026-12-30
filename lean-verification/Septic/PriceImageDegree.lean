import Septic.PriceImageSeries
import Septic.PriceCastelSystem

/-! Записка 58. §8. Род и степень нормализованного образа линейной серии. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

namespace ImageSeries

theorem curve [IsAlgClosed k] [FiniteDimensional k V]
    (h : ImageSeries V b U W) (hc : CurveField k D) (hv : 1 < finrank k V) :
    CurveField k U := by
  obtain ⟨e⟩ := h.linear
  letI : FiniteDimensional k W := e.symm.finiteDimensional
  obtain ⟨y,_,he⟩ := series_generators (W:=W)
  rw [h.gen] at he
  refine ⟨fg_def.mpr ⟨_,Set.finite_range y,he⟩,le_antisymm
    ((trdeg_le_of_injective U.val U.val.injective).trans hc.trdeg.le) ?_⟩
  apply Cardinal.one_le_iff_ne_zero.mpr
  intro hz
  haveI : Algebra.IsAlgebraic k U := trdeg_eq_zero_iff.mp hz
  have hu : U = ⊥ := eq_bot_of_isAlgClosed_of_isAlgebraic U
  letI : FiniteDimensional k U := by rw [hu];infer_instance
  have hh := Submodule.finrank_le W
  rw [e.finrank_eq,IntermediateField.finrank_eq_one_iff.mpr hu] at hh
  exact hv.not_ge hh

theorem degree_product (k : Type) [Field k] [Algebra k D]
    (U : IntermediateField k D) (z : U) :
    finrank k⟮z.val⟯ D = finrank k⟮z⟯ U * finrank U D := by
  have he : k⟮z⟯.map U.val = k⟮z.val⟯ := by rw [adjoin_map,Set.image_singleton];rfl
  let e := (equivMap k⟮z⟯ U.val).trans (equivOfEq he)
  rw [finrank_mul_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl D) rfl).symm

theorem degree [IsAlgClosed k] [CharZero D] (h : ImageSeries V b U W)
    (hc : CurveField k D) (hd : Degree k f m) (hv : V ≤ divisorSpace k f)
    {z : U} (hz : z ∈ W) (ht : Transcendental k z) :
    0 < finrank k⟮z⟯ U * finrank U D ∧ finrank k⟮z⟯ U * finrank U D ≤ m := by
  have ht' : Transcendental k z.val :=
    fun ha => ht ((isAlgebraic_algHom_iff U.val U.val.injective).mp ha)
  letI := finite_parameter hc.fg hc.trdeg ht'
  rw [← degree_product]
  refine ⟨finrank_pos,?_⟩
  have he := mul_div_cancel_right₀ z.val h.ne
  have hh := pencil_degree hc hd (hv (h.mul z hz)) (hv h.base) (by rwa [he])
  rwa [he] at hh

theorem kernel [Finite G] (h : ImageSeries V b U W)
    (hi : Function.Injective τ) (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V) :
    Nat.card (restricted τ U (h.stable hs)).ker ∣ finrank U D := by
  let J := (restricted τ U (h.stable hs)).ker
  let ρ := τ.comp J.subtype
  have hρ : Function.Injective ρ := hi.comp J.subtype_injective
  let L := fixedField ρ.range
  have he : U ≤ L := by
    intro x hx
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨u,rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp u.property) (⟨x,hx⟩ : U))
  letI : Algebra U L := (inclusion he).toAlgebra
  letI : IsScalarTower U L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Nat.card J ∣ finrank U D
  have hd : finrank L D = Nat.card J := (Cost.action_size hρ).2
  exact ⟨finrank U L,by rw [← hd,mul_comm,finrank_mul_finrank]⟩

end ImageSeries

end Septic.Price
