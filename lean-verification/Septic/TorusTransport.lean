import Septic.TorusRoute
import Septic.TorusFlips

/-! Записка 57. §2. Перенос всей башни вместе с полями аргументов при смене объемлющего поля. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

variable {M : Type} [Field M] [Algebra k M]

theorem Move.map (h : Move E F d) (j : Ω →ₐ[k] M) : Move (E.map j) (F.map j) d := by
  obtain ⟨D,hd,ht,z,hz,rfl⟩ := h
  refine ⟨D.map j,map_mono j hd,?_,j z,?_,?_⟩
  · rwa [← (equivMap D j).trdeg_eq]
  · exact transport_algebraic j.toRingHom (fun a : D =>
      algebraic_mem_of (E:=k) (S:=D.map j) ⟨a.val,a.property,rfl⟩) hz
  rw [IntermediateField.map_sup,adjoin_map,Set.image_singleton]

theorem Route.map (h : Route E F u) (j : Ω →ₐ[k] M) : Route (E.map j) (F.map j) u := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (a.map j) ih

theorem Move.within (h : Move E F d) (hf : F ≤ L) :
    Move (restrict (h.le.trans hf)) (restrict hf) d := by
  obtain ⟨D,hd,ht,z,hz,rfl⟩ := h
  have he : E ≤ L := le_sup_left.trans hf
  have hl := hd.trans he
  let z' : L := ⟨z,hf ((show k⟮z⟯ ≤ E ⊔ k⟮z⟯ from le_sup_right) (mem_adjoin_simple_self k z))⟩
  refine ⟨restrict hl,?_,?_,z',?_,?_⟩
  · intro a ha
    exact (mem_restrict he _).mpr (hd ((mem_restrict hl _).mp ha))
  · rwa [← (restrict_algEquiv hl).trdeg_eq]
  · let T := restrict hl
    let j := IsScalarTower.toAlgHom T L Ω
    apply (isAlgebraic_algHom_iff j j.injective).mp
    rw [← algebraic_lift T]
    change IsAlgebraic (lift (restrict hl)) z
    rwa [lift_restrict]
  apply lift_injective L
  rw [lift_restrict]
  change _ = (restrict he ⊔ k⟮z'⟯).map L.val
  rw [IntermediateField.map_sup]
  change _ = lift (restrict he) ⊔ lift k⟮z'⟯
  rw [lift_restrict,lift_adjoin_simple]

theorem Route.within (h : Route E F u) (hf : F ≤ L) :
    Route (restrict (h.le.trans hf)) (restrict hf) u := by
  induction h with
  | nil => exact .nil _
  | cons a b ih => exact .cons (a.within (b.le.trans hf)) (ih hf)

theorem generated_map (j : Ω →ₐ[k] M) (x : Fin n → Ω) :
    (generated k x).map j = generated k (j ∘ x) := by
  rw [generated,adjoin_map,← Set.range_comp]

theorem generated_within (x : Fin n → Ω) (h : generated k x ≤ L) :
    restrict h = generated k (fun i => (⟨x i,h (inside k x i).property⟩ : L)) := by
  apply lift_injective L
  rw [lift_restrict]
  unfold generated
  rw [lift_adjoin,← Set.range_comp]
  rfl

end Septic.Torus
