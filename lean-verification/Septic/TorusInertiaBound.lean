import Septic.TorusRank

/-! Записка 57. §2. Ограничение суммы аргументов произвольной башни через элементарный абелев фактор инерции. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}

theorem Fixes.next (he : Fixes σ E) (z : Ω) :
    Fixes (σ.comp (pointStab σ z).subtype) (E ⊔ k⟮z⟯) := by
  intro g
  apply (mem_fixingSubgroup_iff _ _).mp
  rw [fixingSubgroup_sup]
  refine ⟨(mem_fixingSubgroup_iff _ _).mpr (he g.val),?_⟩
  let j := k⟮z⟯.val
  have hh : (σ g.val).toAlgHom.comp j = j := by
    apply adjoin_algHom_ext k
    rintro a (ha : a ∈ ({z} : Set Ω))
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact g.property
  exact (mem_fixingSubgroup_iff _ _).mpr (fun a ha =>
    DFunLike.congr_fun hh (⟨a,ha⟩ : k⟮z⟯))

theorem Route.inertia_bound {u : List ℕ} (hr : Route E F u)
    (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    [Finite G] (hi : Inertial V σ) (he : Fixes σ E) (π : Projection G n)
    (ht : ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) : n ≤ u.sum := by
  induction hr generalizing G n with
  | nil =>
    rw [π.trivial (fun g => ht g (he g))]
    exact Nat.zero_le _
  | @cons E A B d u h _ ih =>
    obtain ⟨D,hd,hb,z,hz,rfl⟩ := h
    have hD : Fixes σ D := fun g a ha => he g a (hd ha)
    obtain ⟨r,hr,q,hq⟩ := step_split hc h₂ hi hD hz hb π
    have hh : Inertial V (σ.comp (pointStab σ z).subtype) := fun g => hi g.val
    have hu : r ≤ u.sum := ih hh (he.next z) q (fun g hg => hq g (ht g.val hg))
    rw [List.sum_cons]
    exact hr.trans (Nat.add_le_add_left hu d)

end Septic.Torus
