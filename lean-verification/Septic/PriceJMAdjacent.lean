import Septic.PriceJMOperators
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Записка 58. §8. Стандартные образующие на семи буквах и вложение стабилизатора. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm


def adj (i : ℕ) : Perm (Fin 7) := swap (Fin.ofNat 7 i) (Fin.ofNat 7 (i+1))

theorem sign_adj {i : ℕ} (hi : i < 6) : sign (adj i) = -1 := by
  apply sign_swap
  exact (by decide : ∀ i : Fin 6, Fin.ofNat 7 i.val ≠ Fin.ofNat 7 (i.val+1)) ⟨i,hi⟩

set_option maxHeartbeats 1500000 in
theorem adj_chain (ρ : Perm (Fin 7) →* Module.End k V) :
    Chain (fun i => ρ (adj i)) 7 := by
  constructor
  · intro i _
    rw [← map_mul,adj,swap_mul_self,map_one]
  · intro i j hi hj
    have hh : ∀ i j : Fin 6, i.val+1 < j.val → ∀ x : Fin 7,
        (adj i.val * adj j.val) x = (adj j.val * adj i.val) x := by decide +kernel
    show ρ _ * ρ _ = ρ _ * ρ _
    rw [← map_mul,← map_mul,Perm.ext (hh ⟨i,by omega⟩ ⟨j,by omega⟩ hi)]
  intro i hi
  have hh : ∀ i : Fin 5, ∀ x : Fin 7,
      (adj i.val * adj (i.val+1) * adj i.val) x =
      (adj (i.val+1) * adj i.val * adj (i.val+1)) x := by decide +kernel
  simp only [← map_mul]
  exact congrArg ρ (Perm.ext (hh ⟨i,by omega⟩))

def firstSix : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
noncomputable def stabilizer : Perm (Fin 6) →* Perm (Fin 7) := viaEmbeddingHom firstSix

theorem stabilizer_inj : Function.Injective stabilizer := viaEmbeddingHom_injective _

theorem stabilizer_sign (g : Perm (Fin 6)) : sign (stabilizer g) = sign g :=
  sign_extendDomain g (ofInjective firstSix.1 firstSix.2)

theorem stabilizer_adj (i : Fin 5) : stabilizer (swap i.castSucc i.succ) = adj i.val := by
  have he (j : Fin 6) : firstSix j = Fin.ofNat 7 j.val := by
    exact (by decide : ∀ j : Fin 6, firstSix j = Fin.ofNat 7 j.val) j
  apply Perm.ext
  intro x
  by_cases hx : x ∈ Set.range firstSix
  · obtain ⟨j,rfl⟩ := hx
    rw [stabilizer,viaEmbeddingHom_apply,viaEmbedding_apply,
      Function.Injective.map_swap firstSix.injective,he i.castSucc,he i.succ]
    rfl
  have hn (j : Fin 6) : x ≠ firstSix j := fun hh => hx ⟨j,hh.symm⟩
  have hl := hn i.castSucc
  have hr := hn i.succ
  rw [he] at hl hr
  rw [stabilizer,viaEmbeddingHom_apply,viaEmbedding_apply_of_notMem _ _ _ hx,adj,
    swap_apply_of_ne_of_ne hl hr]

end JM

end Septic.Price
