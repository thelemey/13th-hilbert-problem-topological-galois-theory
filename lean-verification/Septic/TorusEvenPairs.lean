import Septic.TorusMoment
import Septic.TorusPairDescent

/-! Записка 57. §4. Спуск с чётной монодромией от инвариантного паросочетания к двум параметрам. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

open Descent
variable {L : IntermediateField K Ω}

theorem even_permutation [CharZero Ω] (hk : (orientation 7).base k x ≤ K)
    (hi : Function.Injective x) (z : Label → L) (hz : ∀ i, (z i).val = x i)
    (g : L ≃ₐ[K] L) (e : Equiv.Perm Label) (he : ∀ i, g (z i) = z (e i)) : e ∈ A7 := by
  have hd : delta x ∈ K := hk ((show k⟮(orientation 7).eval x⟯ ≤ (orientation 7).base k x
    from le_sup_right) (mem_adjoin_simple_self _ _))
  let t : K := ⟨_,hd⟩
  have ht : delta z = algebraMap K L t := by
    apply Subtype.ext
    have hh := map_delta L.val.toRingHom z
    rw [show L.val.toRingHom ∘ z = x from funext hz] at hh
    exact hh
  have hu : Function.Injective z := fun i j h =>
    hi ((hz i).symm.trans ((congrArg Subtype.val h).trans (hz j)))
  apply (delta_fixed_iff hu e).mp
  have hh := map_delta g.toRingEquiv.toRingHom z
  rw [show g.toRingEquiv.toRingHom ∘ z = z ∘ e from funext he] at hh
  rw [← hh,ht]
  exact g.commutes t

theorem even_pair_descent [CharZero Ω] (H : Subgroup (L ≃ₐ[K] L))
    (hk : (orientation 7).base k x ≤ K) (z : Label → L) (hz : ∀ i, (z i).val = x i)
    (hi : AlgebraicIndependent k x) (π : H →* Equiv.Perm Label)
    (hg : ∀ g : H, ∀ i, g.val (z i) = z (π g i)) (hm : matched π a) :
    Descends (fixedBase H) x 2 := by
  let w := differences z a
  let j := L.val.toRingHom
  have ha : AlgebraicIndependent k z := AlgebraicIndependent.of_comp (L.val.restrictScalars k)
    (show AlgebraicIndependent k (L.val.restrictScalars k ∘ z) from
      (show L.val.restrictScalars k ∘ z = x from funext hz).symm ▸ hi)
  have he (g : H) : π g ∈ A7 := even_permutation hk hi.injective z hz g.val _ (hg g)
  have hv (g : H) (i) : g.val (w i) = w (π g i) :=
    hm.equivariant g g.val.toRingEquiv.toRingHom (hg g) i
  have hu (g : H) (i) : g.val (balance w i) = balance w (π g i) :=
    balance_equivariant g.val.toRingEquiv.toRingHom (he g) (hv g) i
  let e : Equiv.Perm Label := ⟨a,a,hm.1,hm.1⟩
  have hh : unorderedField k x ≤ K :=
    (show unorderedField k x ≤ (orientation 7).base k x from le_sup_left).trans hk
  refine equivariant_descent H hh z hz hi.injective π hg (balance w) (hm.balance_injective ha) hu ?_
  rw [balance_map]
  exact balance_bound k (j ∘ w) e (fun i =>
    (congrArg j (hm.opposite z i)).trans (map_neg j _)) (j.injective.comp (hm.injective ha))

end Septic.Torus
