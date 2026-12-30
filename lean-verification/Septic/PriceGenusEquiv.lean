import Septic.FunctionGenus

/-! Записка 58. §8. Перенос лакун Вейерштрасса и рода при изоморфизме полей. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k U D : Type} [Field k] [Field U] [Field D] [Algebra k U] [Algebra k D]
    {n : ℕ} {f : Fin n → U} {v : Valuation U ℤᵐ⁰} {z : U}

theorem place_pull (e : D ≃ₐ[k] U) (hv : CurvePlace k v) :
    CurvePlace k (v.comap e.toAlgHom.toRingHom) :=
  ⟨hv.1.comp e.surjective,fun a => by
    change v (e (algebraMap k D a)) ≤ 1
    rw [e.commutes]
    exact hv.2 a⟩

theorem place_return (e : D ≃ₐ[k] U) (v : Valuation U ℤᵐ⁰) :
    (v.comap e.toAlgHom.toRingHom).comap e.symm.toAlgHom.toRingHom = v := by
  ext x
  change v (e (e.symm x)) = _
  rw [e.apply_symm_apply]

theorem pole_pull (e : D ≃ₐ[k] U) (h : SinglePole k v n z) :
    SinglePole k (v.comap e.toAlgHom.toRingHom) n (e.symm z) := by
  refine ⟨(map_ne_zero_iff e.symm e.symm.injective).mpr h.1,?_,?_⟩
  · have hh : v.comap e.toAlgHom.toRingHom (e.symm z) = v z := congrArg v (e.apply_symm_apply z)
    simpa only [placeOrder,hh] using h.2.1
  intro w hw hn
  apply h.2.2 _ (place_pull e.symm hw)
  intro he
  apply hn
  rw [← he]
  exact (place_return e.symm w).symm

theorem gap_pull (e : D ≃ₐ[k] U) (v : Valuation U ℤᵐ⁰) :
    {i | IsGap k (v.comap e.toAlgHom.toRingHom) i} = {i | IsGap k v i} := by
  ext i
  constructor
  · exact fun h => ⟨h.1,by rintro ⟨x,hx⟩;exact h.2 ⟨_,pole_pull e hx⟩⟩
  intro h
  refine ⟨h.1,?_⟩
  rintro ⟨x,hx⟩
  have hh := pole_pull e.symm hx
  rw [place_return] at hh
  exact h.2 ⟨_,hh⟩

theorem genus_equiv (e : U ≃ₐ[k] D) : gapGenus k U = gapGenus k D := by
  unfold gapGenus
  congr 1
  ext n
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨_,place_pull e.symm hw,by rw [gap_pull,he]⟩
  rintro ⟨w,hw,he⟩
  exact ⟨_,place_pull e hw,by rw [gap_pull,he]⟩

end Septic.Price
