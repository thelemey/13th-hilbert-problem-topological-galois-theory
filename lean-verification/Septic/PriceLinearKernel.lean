import Septic.PriceDoubleKernel
import Septic.PriceHalfCharacter

/-! Записка 58. §5. Ограничения на ядро действия на отношениях двух сечений. -/
namespace Septic.Price
open Equiv Module
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

theorem killed_five [Finite G] {J : Type} [Group J] {ψ : G →* J}
    (e : G ≃* (Perm (Fin 2) × alternatingGroup (Fin 5)))
    (f : G →* Module.End k V) (hd : finrank k V = 2)
    (hf : ∀ g, f g = 1 → ψ g = 1) : 60 ≤ Nat.card ψ.ker := by
  let A := alternatingGroup (Fin 5)
  let j := MonoidHom.inr (Perm (Fin 2)) A
  have hj : Function.Injective j := fun _ _ he => congrArg Prod.snd he
  let i := e.symm.toMonoidHom.comp j
  have hi : Function.Injective i := e.symm.injective.comp hj
  have hh (g : A) : i g ∈ ψ.ker := by
    apply MonoidHom.mem_ker.mpr
    apply hf
    exact DFunLike.congr_fun (trivial_five (f.comp i) hd) g
  let u : A → ψ.ker := fun g => ⟨i g,hh g⟩
  have hu : Function.Injective u := fun _ _ h => hi (congrArg (fun x : ψ.ker => x.val) h)
  have hc : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  rw [← hc]
  exact Nat.card_le_card_of_injective u hu

theorem scalar_end [Finite G] (h : ∀ J : Subgroup G, J.index ≠ 2) {t : G}
    (ht : orderOf t = 2) (f : G →* Module.End k V) (hd : finrank k V = 2) :
    ∃ c : k, f t = c • (1 : Module.End k V) := by
  let e := LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq k V hd)
  have he := scalar_of_no_half h ht (e.toMonoidHom.comp f)
  refine ⟨e (f t) 0 0,e.injective ?_⟩
  rw [map_smul,map_one]
  exact he

end Septic.Price
