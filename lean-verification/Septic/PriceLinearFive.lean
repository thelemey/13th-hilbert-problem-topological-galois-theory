import Septic.PriceCentralProduct
import Septic.PriceTwoDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free

/-! Записка 58. §5. Линейные представления пучка в двух случаях с образом A₅. -/
namespace Septic.Price
open Equiv Module
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

theorem trivial_five (f : alternatingGroup (Fin 5) →* Module.End k V)
    (hd : finrank k V = 2) : f = 1 := by
  let A := alternatingGroup (Fin 5)
  have hc : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card A by rw [hc];decide)
  let e := LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq k V hd)
  have hz : Subgroup.center A = ⊥ := alternatingGroup.center_eq_bot (by rw [Nat.card_fin];decide)
  have hn := no_simple_two hz ht (e.toMonoidHom.comp f)
  rcases f.normal_ker.eq_bot_or_eq_top with h|h
  · exact (hn (e.injective.comp ((MonoidHom.ker_eq_bot_iff f).mp h))).elim
  exact MonoidHom.ker_eq_top_iff.mp h

theorem no_linear_product (e : G ≃* (Perm (Fin 2) × alternatingGroup (Fin 5)))
    (f : G →* Module.End k V) (hd : finrank k V = 2) : ¬ Function.Injective f := by
  intro hi
  let j := MonoidHom.inr (Perm (Fin 2)) (alternatingGroup (Fin 5))
  have hj : Function.Injective j := fun _ _ he => congrArg Prod.snd he
  let r := (f.comp e.symm.toMonoidHom).comp j
  have hr : Function.Injective r := hi.comp (e.symm.injective.comp hj)
  obtain ⟨a,ha⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  exact ha (hr (by rw [trivial_five r hd];rfl))

theorem no_linear_central {H : Subgroup (Perm Label)}
    {t : H} (hc : Nat.card H = 120) (ht : orderOf t = 2)
    (hz : ∀ g : H, g*t = t*g) (f : H →* Module.End k V) (hd : finrank k V = 2) :
    ¬ Function.Injective f := by
  obtain ⟨e⟩ := central_product hc ht hz
  exact no_linear_product e f hd

end Septic.Price
