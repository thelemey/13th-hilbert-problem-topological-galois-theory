import Septic.CostPlaneLower
import Septic.CostPlaneFree
import Septic.CostMatrixClosure

/-! Записка 60. §4. Точное число геометрических точек общего линейного сечения. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

theorem plane_points_map {L : Type} [Field L] (f : L →+* M)
    {B : Fin n × Fin (m+1) → L} (h : ∀ i, f (B i) = A i) :
    Nonempty (PlanePoints B ↪ PlanePoints A) := by
  have hm (t : PlanePoints B) : PlaneSol A (f ∘ t.val) := by
    refine ⟨by simp [t.property.1],fun j => ?_⟩
    have hh := congrArg f (t.property.2 j)
    simpa only [plane,map_sum,map_pow,map_mul,h,Function.comp_apply,map_zero] using hh
  refine ⟨⟨fun t => ⟨_,hm t⟩,fun s t he => Subtype.ext (funext fun i => f.injective ?_)⟩⟩
  exact congrArg (fun u : PlanePoints A => u.val i) he

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k M] [IsAlgClosed M]

theorem plane_lower (hi : AlgebraicIndependent k A) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    Nonempty (Equiv.Perm (Fin m) ↪ PlanePoints A) := by
  obtain ⟨L,B,hL,hB,hg,he⟩ := matrix_closure hi
  obtain ⟨f⟩ := plane_lower_closed hB e hr
  obtain ⟨g⟩ := plane_points_map L.val.toRingHom (B:=B) (A:=A) he
  exact ⟨f.trans g⟩

open scoped Nat in
theorem plane_count (hi : AlgebraicIndependent k A) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    Finite (PlanePoints A) ∧ Nat.card (PlanePoints A) = m ! := by
  obtain ⟨V,hV,hA⟩ := plane_place hi e
  obtain ⟨g⟩ := plane_lower hi e hr
  obtain ⟨f⟩ := plane_upper hA hr (g 1)
  haveI : Finite (PlanePoints A) := Finite.of_injective f f.injective
  have he := le_antisymm (Nat.card_le_card_of_injective f f.injective)
    (Nat.card_le_card_of_injective g g.injective)
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin m)),Fintype.card_perm,Fintype.card_fin] at he
  exact ⟨inferInstance,he⟩

end Septic.Cost
