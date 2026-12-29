import Septic.HasseSwap
import Septic.HasseSplitting

/-! Записка 55. §2, лемма 2. Построение поля упорядоченных корней. Группа S₇ и степень 5040. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Equiv

structure Cover (k : Type) [Field k] [Algebra k M] (t : M) (z : Label → M) : Prop where
  trans : Transcendental k t
  roots : RootLabels t t (t^6) z
  gen : adjoin k⟮t⟯ (Set.range z) = ⊤

variable [CharP k 17] [IsAlgClosed k]

include ht in
theorem construct [IsAlgClosed M] :
    ∃ (L : IntermediateField k M) (s : L) (y : Label → L), (s : M) = t ∧
      Cover k s y := by
  obtain ⟨z,hr⟩ := labels ht
  let L := k⟮t⟯ ⊔ adjoin k (Set.range z)
  let s : L := ⟨t,(show k⟮t⟯ ≤ L from le_sup_left) (mem_adjoin_simple_self k t)⟩
  let y (i : Label) : L := ⟨z i,(show adjoin k (Set.range z) ≤ L from le_sup_right) (subset_adjoin k _ (Set.mem_range_self i))⟩
  have hs : Transcendental k s := fun ha => ht (ha.algHom L.val)
  have hy : RootLabels s s (s^6) y := by
    refine ⟨fun _ _ he => hr.inj (congrArg L.val he),fun i => L.val.injective ?_,?_⟩
    · exact hr.roots i
    intro x hx
    obtain ⟨i,hi⟩ := hr.all (L.val x) (congrArg L.val hx)
    exact ⟨i,L.val.injective hi⟩
  have he : k⟮s⟯ ⊔ adjoin k (Set.range y) = ⊤ := by
    apply lift_injective L
    rw [lift_top]
    change (k⟮s⟯ ⊔ adjoin k (Set.range y)).map L.val = L
    rw [IntermediateField.map_sup,adjoin_map,adjoin_map,Set.image_singleton,← Set.range_comp]
    rfl
  refine ⟨L,s,y,rfl,hs,hy,eq_top_iff.mpr fun x _ => ?_⟩
  change x ∈ (adjoin k⟮s⟯ (Set.range y)).restrictScalars k
  rw [restrictScalars_adjoin_eq_sup,he]
  trivial

variable (m : Cover k t z)
include m

theorem Cover.galois : ∃ ρ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M),
    ∀ g i, ρ g (z i) = z (g i) := by
  letI := charP_of_injective_algebraMap' k M 17
  obtain ⟨hc,hi,_⟩ := field_properties m.trans m.roots m.gen
  have he := full hc m.trans m.roots m.gen
  have hr (g : Perm Label) : ∃ σ : M ≃ₐ[k⟮t⟯] M, ∀ i, σ (z i) = z (g i) :=
    Ninety.member.mp (show g ∈ Ninety.group k t z by rw [he];trivial)
  choose σ hσ using hr
  let φ : Perm Label →* (M ≃ₐ[k⟮t⟯] M) := {
    toFun := σ
    map_one' := label_ext m.gen (hσ 1)
    map_mul' := fun g u => label_ext m.gen fun i => by
      change σ (g*u) (z i) = σ g (σ u (z i))
      rw [hσ,hσ,hσ,Perm.mul_apply] }
  have hin : Function.Injective φ := by
    intro g u hu
    apply Equiv.ext
    intro i
    exact m.roots.inj ((hσ g i).symm.trans ((DFunLike.congr_fun
      (show σ g = σ u from hu) (z i)).trans (hσ u i)))
  have hon : Function.Surjective φ := by
    intro τ
    obtain ⟨p,_,hp⟩ := permuting m.roots τ
    exact ⟨p,label_ext m.gen fun i => (hσ p i).trans (hp i).symm⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hin,hon⟩,hσ⟩

theorem Cover.properties : CurveField k M ∧ IsGalois k⟮t⟯ M ∧
    finrank k⟮t⟯ M = 5040 ∧
    ∃ ρ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M), ∀ g i, ρ g (z i) = z (g i) := by
  obtain ⟨hc,hi,hf⟩ := field_properties m.trans m.roots m.gen
  obtain ⟨ρ,hρ⟩ := m.galois
  refine ⟨hc,hi,?_,ρ,hρ⟩
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr ρ.toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

end Septic.HasseWitt
