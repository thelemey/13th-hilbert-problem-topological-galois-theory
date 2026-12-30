import Septic.TorusWeight
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 57. §§2,4. Реализация каждой перестановки, сохраняющей дополнительный инвариант. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

theorem lift_over {L : IntermediateField k Ω} [IsGalois K Ω] (hk : K ≤ L)
    (σ : L ≃ₐ[k] L) (hs : ∀ b : L, b.val ∈ K → σ b = b) :
    ∃ g : Ω ≃ₐ[K] Ω, ∀ b : L, g b.val = (σ b).val := by
  let A := extendScalars hk
  let τ : A ≃ₐ[K] A := AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv)
    fun c => hs (inclusion hk c) c.property
  exact ⟨τ.liftNormal Ω,fun b => τ.liftNormal_commutes Ω b⟩

theorem Weight.fixed (W : Weight n) (σ : Ω ≃ₐ[k] Ω) (e : Equiv.Perm (Fin n))
    (hf : ∀ i, σ (x i) = x (e i)) (hw : W.eval (x ∘ e) = W.eval x) :
    ∀ a ∈ W.base k x, σ a = a := by
  let f := σ.toRingEquiv.toRingHom
  intro a ha
  unfold base unorderedField at ha
  rw [← adjoin_union] at ha
  induction ha using adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i,rfl⟩|h
    · exact points_invariant f e hf i
    rw [Set.mem_singleton_iff.mp h]
    exact (W.natural f x).trans ((congrArg W.eval (show f ∘ x = x ∘ e from funext hf)).trans hw)
  | algebraMap a => exact σ.commutes a
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,ha]

theorem Weight.realize (W : Weight n) [IsGalois (W.base k x) Ω]
    (hi : AlgebraicIndependent k x) (e : Equiv.Perm (Fin n)) (hw : W.eval (x ∘ e) = W.eval x) :
    ∃ g : Ω ≃ₐ[W.base k x] Ω, ∀ i, g (x i) = x (e i) := by
  let L := generated k x
  let z := inside k x
  have he : generated k (x ∘ e) = generated k x := by
    rw [generated,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  obtain ⟨σ,hs⟩ := move_generators hi (hi.comp e e.injective) he
  have hf (i) : σ (z i) = z (e i) := Subtype.ext (hs i)
  have hw' : W.eval (z ∘ e) = W.eval z := by
    let j := L.val.toRingHom
    apply j.injective
    rw [W.natural,W.natural]
    exact hw
  have hc : ∀ b : L, b.val ∈ W.base k x → σ b = b := by
    intro b hb
    apply W.fixed σ e hf hw'
    have hm : b.val ∈ (W.base k z).map L.val := by rw [W.base_map];exact hb
    obtain ⟨c,hh,hc⟩ := hm
    exact (show c = b from Subtype.ext hc) ▸ hh
  obtain ⟨g,hg⟩ := lift_over (W.base_le k x) σ hc
  exact ⟨g,fun i => (hg (z i)).trans (hs i)⟩

end Septic.Torus
