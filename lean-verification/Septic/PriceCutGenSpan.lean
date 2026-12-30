import Septic.PriceCutGenForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Записка 58. §3. Полнота линейных форм на скрутке через независимость вложений. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {S : Set (Vec n M)}
variable {P : Type} [Field P] [Algebra k P] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {π : (M ≃ₐ[E] M) → G}

theorem separator [Finite G] (hu : Function.Injective ρ) (hc : Over R c)
    (hp : ∀ (σ : M ≃ₐ[E] M) p, σ (j p) = j (ρ (π σ) p))
    (hx : x ≠ 0) : ∃ a ∈ forms R π, dotProduct a x ≠ 0 := by
  letI := Fintype.ofFinite G
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let d (g : G) := R g⁻¹ x i
  have hd : d 1 ≠ 0 := by simpa only [d,inv_one,map_one,Module.End.one_apply] using hi
  by_contra! h
  have hl : LinearIndependent M (fun g : G => fun p => j (ρ g p)) :=
    (linearIndependent_monoidHom P M).comp
      (fun g => (j.comp (ρ g).toAlgHom).toRingHom.toMonoidHom)
      (fun _ _ he => hu (AlgEquiv.ext fun a => j.injective (DFunLike.congr_fun he a)))
  have he : ∑ g, d g • (fun p => j (ρ g p)) = 0 := by
    funext p
    have hh := h _ (average_mem hc hp i p)
    rw [average_apply hc] at hh
    rw [Finset.sum_apply]
    exact (sum_congr rfl fun g _ => mul_comm (d g) (j (ρ g p))).trans hh
  exact hd (Fintype.linearIndependent_iff.mp hl d he 1)

theorem dual_dot (f : Module.Dual M (Vec n M)) (a : Vec n M) :
    f a = dotProduct a (fun i => f (Pi.single i 1)) := by
  have he : ∑ i, a i • (Pi.single i 1 : Vec n M) = a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he,map_sum]
  exact sum_congr rfl fun i _ => map_smul f (a i) _

theorem forms_span [Finite G] (hu : Function.Injective ρ) (hc : Over R c)
    (hp : ∀ (σ : M ≃ₐ[E] M) p, σ (j p) = j (ρ (π σ) p)) :
    Submodule.span M (forms R π : Set (Vec n M)) = ⊤ := by
  by_contra hn
  let W := Submodule.span M (forms R π : Set (Vec n M))
  obtain ⟨f,hf,he⟩ := W.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  let x (i : Fin n) := f (Pi.single i 1)
  have hx : x ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    exact (dual_dot f v).trans (show dotProduct v x = 0 by rw [hz,dotProduct_zero])
  obtain ⟨a,ha,hh⟩ := separator hu hc hp hx
  have hm : f a ∈ W.map f := ⟨a,Submodule.subset_span ha,rfl⟩
  rw [he,Submodule.mem_bot] at hm
  exact hh ((dual_dot f a).symm.trans hm)

end CutGen

end Septic.Price
