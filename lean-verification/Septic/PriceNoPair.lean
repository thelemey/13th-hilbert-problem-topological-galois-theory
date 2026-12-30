import Septic.PriceSeriesRestriction
import Septic.PriceFiveWeights

/-! Записка 58. §7. Исключение стабилизатора пары на семи буквах. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv

theorem no_pair (e : G ≃* (Perm (Fin 2) × Perm (Fin 5)))
    (h : CurveField k M) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hb : Bundle τ 4) : False := by
  have hc : Nat.card G = 240 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin]
    decide
  have hg := hb.hurwitz h hi ho (by decide) (by omega)
  let A := alternatingGroup (Fin 5)
  have he : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  let j := MonoidHom.inr (Perm (Fin 2)) (Perm (Fin 5))
  have hj : Function.Injective j := fun _ _ he => congrArg Prod.snd he
  let t := e.symm.toMonoidHom.comp j
  let ι := t.comp A.subtype
  have hι : Function.Injective ι := e.symm.injective.comp (hj.comp A.subtype_injective)
  obtain ⟨V,hV,hd,r,hr⟩ := hb.representation ι hι h hi ho (by decide) (by omega) (by omega)
  exact hr (small_five (r.comp t) (by omega))

end Septic.Price
