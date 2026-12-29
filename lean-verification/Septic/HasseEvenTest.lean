import Septic.HasseEvenField
import Septic.FrobeniusObstruction

/-! Записка 55. §7. Переход от вырожденности пространства систем записки 54 к обоим утверждениям в характеристике нуль. -/
namespace Septic.HasseWitt
open IntermediateField Equiv
open scoped IntermediateField
variable {B M : Type} [Field B] [Field M] [Algebra B M] {y : Label → M}
    (σ : Perm Label ≃* (M ≃ₐ[B] M)) (hσ : ∀ g i, σ g (y i) = y (g i))

include hσ in
theorem even_test [FiniteDimensional B M] {V : ValuationSubring M}
    {k : Type} [Field k] [IsAlgClosed k] [Algebra k (Resid V)] [CharP (Resid V) 17]
    (τ : A7 →* (Resid V ≃ₐ[k] Resid V))
    (hr : ∀ (g : A7) w u, Reduces V w u → Reduces V (σ g.val w) (τ g u))
    (hi : Function.Injective y) {l : B} (hl : Reduces V (algebraMap B M l) 14)
    (hc : CurveField k (Resid V)) (hz : Frobenius.Vanishes τ) :
    OneRootTest (evenField σ) y (algebraMap B M l) := by
  letI := even_isGalois σ
  obtain ⟨π,hπ⟩ := even_isomorphism σ
  have hp : PermutesSeven π y := fun g i => (hπ g _).trans (hσ g.val i)
  have he (g : A7) (w : M) (u : Resid V) (hw : Reduces V w u) :
      Reduces V (π g w) (τ g u) := by rw [hπ];exact hr _ _ _ hw
  let d : evenField σ := ⟨_,(evenField σ).algebraMap_mem l⟩
  rintro i w hw ⟨s,hs⟩
  exact Frobenius.one_field (l:=d) (s:=s) π hp hi hw hs.symm he hl hc hz

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a b c : Ω} {x : Label → Ω}
    {U D : IntermediateField k Ω} (τ : Perm Label ≃* (labelField U x ≃ₐ[U] labelField U x))
    (hτ : ∀ g i, τ g (labelIn U x i) = labelIn U x (g i))

include hτ in
theorem from_even_field [CharZero Ω] [IsAlgClosed Ω] {l : k} (hx : RootLabels a b c x)
    (hc : coeffField k a b c ≤ U) (hd : D ≤ U)
    (ht : OneRootTest (evenField τ) (labelIn U x)
      (algebraMap U (labelField U x) (algebraMap k U l))) :
    Conclusion a b c x (orientedBase k a b c x ⊔ D) (algebraMap k Ω l) := by
  obtain ⟨_,_,_,hr⟩ := over_coeff hx hc
  letI := (label_galois hr).1
  obtain ⟨π,hπ⟩ := even_isomorphism τ
  have hp : ∀ g i, π g (labelIn U x i) = labelIn U x (g • i) :=
    fun g i => (hπ g _).trans (hτ g.val i)
  exact descend_conclusion (labelField U x).val.toRingHom π hp (fun _ => rfl)
    (lift_oriented τ hτ hc hd) hx le_sup_left ht

end Septic.HasseWitt
