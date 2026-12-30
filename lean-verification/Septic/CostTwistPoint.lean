import Septic.CostTwistDescend
import Septic.CostTwistRegular
import Septic.CostOrbit
import Septic.FieldDegrees

/-! Записка 60. §4. Поле определения замкнутой точки скрученного сечения и его степень. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {F : IntermediateField k M}

open Descent
open scoped Nat

theorem PermutesRoots.conjugate (hx : PermutesRoots F x) (hb : ∀ u, B u ∈ F)
    (ht : PlaneSol (twisted x B) t) (σ : M ≃ₐ[F] M) : PlaneSol (twisted x B) (σ ∘ t) := by
  obtain ⟨g,hg⟩ := hx σ
  let f := σ.toRingEquiv.toRingHom
  have he (u) : f (B u) = B u := σ.commutes (⟨_,hb u⟩ : F)
  refine ⟨by simp [ht.1],fun j => ?_⟩
  have hh := congrArg f (ht.2 j)
  simp only [map_sum,map_pow,twist_plane_action (σ:=f) hg he,map_zero] at hh
  exact (Equiv.sum_comp g (fun i => plane (twisted x B) (f ∘ t) i ^ (j.val+1))).symm.trans hh

theorem PermutesRoots.point [CharZero M] [IsAlgClosed M] (hx : PermutesRoots F x)
    (hb : ∀ u, B u ∈ F) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r)
    (hs : StandardPlaces r (twisted x B)) :
    ∃ (t : Fin (m+1) → M) (E : IntermediateField k M), PlaneSol (twisted x B) t ∧
      E = (adjoin F (Set.range t)).restrictScalars k ∧ F ≤ E ∧ (∀ j, t j ∈ E) ∧
      0 < extensionDegree F E ∧ extensionDegree F E ≤ m ! := by
  obtain ⟨V,hV,hA⟩ := hs e
  obtain ⟨t,ht⟩ := plane_sol_exists hA
  obtain ⟨f⟩ := plane_upper hA hr ⟨t,ht⟩
  have he := orbit_degree (K:=F) (t:=t) (P:=PlaneSol (twisted x B)) f (hx.conjugate hb ht)
  rw [Fintype.card_perm,Fintype.card_fin] at he
  let L := adjoin F (Set.range t)
  exact ⟨t,L.restrictScalars k,ht,rfl,fun a ha => L.algebraMap_mem (⟨a,ha⟩ : F),
    fun j => subset_adjoin F _ (Set.mem_range_self j),by rw [degree_restrict];exact he⟩

end Septic.Cost
