import Septic.SlotAction

/-! Записка 41, предложение 7. Формула оператора Q и его
значение на формах с семью сопряжёнными. -/
namespace Septic
open Module Function

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3)
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)

noncomputable def projector (u : Triple)
    (T : (Fin 3 → Label) → Module.End E (Forms k M 3)) :
    Module.End E (Forms k M 3) :=
  LinearMap.id - (7 : E)⁻¹ • ∑ i : Fin 3, ∑ l : Label, T (update (⇑u) i l)

variable {T : (Fin 3 → Label) → Module.End E (Forms k M 3)}
    (hT : Transports ρ u T) {y : Label → M} (hy : PermutesSeven ρ y)

include ht hT hy in
omit [CharZero E] in
theorem projector_apply :
    projector u T (wedge k (y ∘ u)) = wedge k (centerSeven y ∘ u) := by
  have hm := trdeg_add_eq k E (A := M)
  rw [trdeg_eq_zero (R := E),add_zero,ht] at hm
  rw [centerSeven_wedge hm.symm,projector,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.smul_apply]
  simp only [LinearMap.sum_apply,transport_apply ρ u hT hy]
  rw [← IsScalarTower.algebraMap_smul M (7 : E)⁻¹,
    ← IsScalarTower.algebraMap_smul M (7 : k)⁻¹,map_inv₀,map_inv₀,map_ofNat,map_ofNat]

include hy in
omit [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] in
theorem PermutesSeven.center : PermutesSeven ρ (centerSeven y) := by
  intro g i
  have he : ∑ l, ρ g (y l) = ∑ l, y l := by
    simp only [hy g]
    exact Equiv.sum_comp g.val y
  simp only [centerSeven,meanSeven,map_sub,map_mul,map_inv₀,map_ofNat,map_sum,he]
  rw [hy g i]

include hy in
omit [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] in
theorem PermutesSeven.translate (t : E) :
    PermutesSeven ρ (fun i => y i + algebraMap E M t) := by
  intro g i
  rw [map_add,hy g i,AlgEquiv.commutes]

include ht hT hy in
omit [CharZero E] in
theorem projector_shift (t : E) :
    projector u T (wedge k ((fun i => y i + algebraMap E M t) ∘ u)) =
      projector u T (wedge k (y ∘ u)) := by
  rw [projector_apply ht ρ u hT (PermutesSeven.translate ρ hy t),
    projector_apply ht ρ u hT hy,centerSeven_add]

end Septic
