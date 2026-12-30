import Septic.TorusCompress
import Septic.TorusSparse
import Septic.InvariantFields

/-! Записка 57. §4. Поле определения разностей и обратной подстановки над полем неподвижных элементов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {G : Type} [Group G] {π : G →* Equiv.Perm (Fin n)} {a : Fin n → Fin n}

open Polynomial Lagrange Descent
variable {L : IntermediateField K Ω}

def fixedBase (H : Subgroup (L ≃ₐ[K] L)) : IntermediateField k Ω :=
  (lift (fixedField H)).restrictScalars k

theorem fixedBase_le (H : Subgroup (L ≃ₐ[K] L)) : K ≤ fixedBase H :=
  fun a ha => (lift (fixedField H)).algebraMap_mem (⟨a,ha⟩ : K)

theorem fixed_lift_rank {B : Type} [Field B] [Algebra B Ω] {M : IntermediateField B Ω}
    [FiniteDimensional B M] [IsGalois B M] (H : Subgroup (M ≃ₐ[B] M)) :
    Module.finrank B (lift (fixedField H)) = H.index := by
  rw [← (liftAlgEquiv (fixedField H)).toLinearEquiv.finrank_eq,degree_fixed_field]

theorem fixedBase_degree [FiniteDimensional K L] [IsGalois K L]
    (H : Subgroup (L ≃ₐ[K] L)) : extensionDegree K (fixedBase H) = H.index := by
  rw [fixedBase,degree_restrict]
  exact fixed_lift_rank H

theorem fixedBase_mem (H : Subgroup (L ≃ₐ[K] L)) (b : L)
    (h : ∀ g : H, g.val b = b) : b.val ∈ fixedBase H :=
  ⟨b,(mem_fixedField_iff _ _).mpr (fun g hg => h ⟨g,hg⟩),rfl⟩

theorem equivariant_descent (H : Subgroup (L ≃ₐ[K] L))
    (hk : unorderedField k x ≤ K) (z : Fin n → L) (hz : ∀ i, (z i).val = x i)
    (hi : Function.Injective x) (π : H →* Equiv.Perm (Fin n))
    (hg : ∀ g : H, ∀ i, g.val (z i) = z (π g i)) (w : Fin n → L)
    (hw : Function.Injective w) (hv : ∀ g : H, ∀ i, g.val (w i) = w (π g i))
    {d : ℕ} (ht : Algebra.trdeg k (unorderedField k (L.val.toRingHom ∘ w)) ≤ d) :
    Descends (fixedBase H) x d := by
  let j := L.val.toRingHom
  have hu : unorderedField k (j ∘ w) ≤ fixedBase H := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨d,rfl⟩
    rw [← points_map,coeff_map]
    exact fixedBase_mem H _ (fun g => points_invariant g.val.toRingEquiv.toRingHom (π g) (hv g) d)
  let r := interpolate univ w z
  have hr (d) : (r.map j).coeff d ∈ fixedBase H := by
    rw [coeff_map]
    exact fixedBase_mem H _ (fun g =>
      interpolate_coeff hw g.val.toRingEquiv.toRingHom (π g) (hg g) (hv g) d)
  refine compress (hk.trans (fixedBase_le H)) hi hu ht hr ?_
  intro i
  rw [Function.comp_apply,eval_map,eval₂_at_apply]
  exact (congrArg j (eval_interpolate_at_node z hw.injOn (mem_univ i))).trans (hz i)

theorem pair_descent [CharZero Ω] (H : Subgroup (L ≃ₐ[K] L))
    (hk : unorderedField k x ≤ K) (z : Fin n → L) (hz : ∀ i, (z i).val = x i)
    (hi : AlgebraicIndependent k x) (π : H →* Equiv.Perm (Fin n))
    (hg : ∀ g : H, ∀ i, g.val (z i) = z (π g i)) (hm : matched π a) :
    Descends (fixedBase H) x (n/2) := by
  let w := differences z a
  let j := L.val.toRingHom
  have ha : AlgebraicIndependent k z := AlgebraicIndependent.of_comp (L.val.restrictScalars k)
    (show AlgebraicIndependent k (L.val.restrictScalars k ∘ z) from
      (show L.val.restrictScalars k ∘ z = x from funext hz).symm ▸ hi)
  have hw : Function.Injective w := hm.injective ha
  have hv (g : H) (i) : g.val (w i) = w (π g i) :=
    hm.equivariant g g.val.toRingEquiv.toRingHom (hg g) i
  let e : Equiv.Perm (Fin n) := ⟨a,a,hm.1,hm.1⟩
  have ht := sparse_field k (j ∘ w) e (fun i =>
    (congrArg j (hm.opposite z i)).trans (map_neg j _))
  exact equivariant_descent H hk z hz hi.injective π hg w hw hv ht

end Septic.Torus
