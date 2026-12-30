import Septic.TorusAlternatingTwo

/-! Записка 57. §4. Полная группа общей ориентированной септики и реализация всех перестановок над полем с дополнительным инвариантом. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

theorem generic_automorphism {n : ℕ} {x : Fin n → Ω} (hi : AlgebraicIndependent k x)
    (ht : generated k x = ⊤) (e : Equiv.Perm (Fin n)) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ i, σ (x i) = x (e i) := by
  have he : generated k (x ∘ e) = generated k x := by
    rw [generated,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  obtain ⟨σ,hs⟩ := move_generators hi (hi.comp e e.injective) he
  let f := (IntermediateField.equivOfEq ht).trans (IntermediateField.topEquiv :
    (⊤ : IntermediateField k Ω) ≃ₐ[k] Ω)
  refine ⟨f.symm.trans (σ.trans f),fun i => ?_⟩
  have h : f.symm (x i) = inside k x i := f.injective (f.apply_symm_apply _)
  rw [AlgEquiv.trans_apply,h,AlgEquiv.trans_apply]
  exact hs i

theorem Weight.realize_on {n : ℕ} {x : Fin n → Ω} (W : Weight n)
    (hi : AlgebraicIndependent k x) (e : Equiv.Perm (Fin n)) (hw : W.eval (x ∘ e) = W.eval x) :
    let K := W.base k x
    let L := generated K x
    ∃ g : L ≃ₐ[K] L, ∀ i, g (inside K x i) = inside K x (e i) := by
  intro K L
  let z := inside K x
  let j := L.val.restrictScalars k
  have ha : AlgebraicIndependent k z := AlgebraicIndependent.of_comp j hi
  have ht : generated k z = ⊤ := by
    have hh : L.restrictScalars k = generated k x := by
      unfold L generated
      rw [restrictScalars_adjoin_eq_sup]
      exact sup_eq_right.mpr (W.base_le k x)
    apply lift_injective (L.restrictScalars k)
    rw [lift_adjoin,lift_top,← Set.range_comp]
    exact hh.symm
  obtain ⟨σ,hσ⟩ := generic_automorphism ha ht e
  have hz : W.eval (z ∘ e) = W.eval z := by
    apply j.toRingHom.injective
    rw [W.natural,W.natural]
    exact hw
  have hs (c : K) : σ (algebraMap K L c) = algebraMap K L c := by
    apply W.fixed σ e hσ hz
    have hm : c.val ∈ (W.base k z).map j := by rw [W.base_map];exact c.property
    obtain ⟨a,ha,hh⟩ := hm
    exact (show a = algebraMap K L c from Subtype.ext hh) ▸ ha
  exact ⟨AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) hs,hσ⟩

theorem oriented_group [CharZero Ω] (hi : AlgebraicIndependent k x) :
    let K := (orientation 7).base k x
    let L := generated K x
    FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ π : (L ≃ₐ[K] L) ≃* A7, ∀ g i, g (inside K x i) = inside K x ((π g).val i) := by
  intro K L
  let z := inside K x
  have he : unorderedField k x ≤ K := le_sup_left
  obtain ⟨hd,hg,π,hπ⟩ := ordered_above he hi.injective
  let ρ := π.codRestrict A7 (fun g =>
    even_permutation le_rfl hi.injective z (fun _ => rfl) g _ (hπ g))
  have hu : Function.Injective ρ := by
    intro g h hgh
    have hh : π g = π h := congrArg Subtype.val hgh
    exact agree (inside_top K x) (fun i => by rw [hπ,hπ,hh])
  have hs : Function.Surjective ρ := by
    intro e
    obtain ⟨g,hg⟩ := (orientation 7).realize_on hi e.val (orientation_even x e.val (Equiv.Perm.mem_alternatingGroup.mp e.property))
    refine ⟨g,Subtype.ext (show π g = e.val from Equiv.ext fun i => ?_)⟩
    exact hi.injective (congrArg Subtype.val ((hπ g i).symm.trans (hg i)))
  exact ⟨hd,hg,MulEquiv.ofBijective ρ ⟨hu,hs⟩,hπ⟩

end Septic.Torus
