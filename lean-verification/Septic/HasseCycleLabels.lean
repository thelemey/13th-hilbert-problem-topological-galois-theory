import Septic.HasseCycleLifts
import Septic.HasseCycleContributions

/-! Записка 55. §5. Реальные перестановки семи меток со всеми заданными числами неподвижных точек. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

theorem count_transfer {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) (m : ℕ) :
    countFixed (e.permCongr σ) m = countFixed σ m := by
  have he : (e.permCongr σ)^m = e.permCongr (σ^m) := (map_pow e.permCongrHom σ m).symm
  unfold countFixed
  rw [he,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  simp

def FiberAction (t : Fin 18) (x : Label → k) (σ : Perm Label) : Prop :=
  sevenPolynomial x = (if t.val = 17 then X^7 + X else family (t.val:k)) ∧
  ∀ i, x (σ i) = (x i)^17

theorem fiber_permutation (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    (t : Fin 18) (swapped : Bool) :
    ∃ (x : Label → k) (σ : Perm Label), FiberAction t x σ ∧
      (∀ m, countFixed σ m = fixed (liftLengths t.val swapped) m) ∧
      (Perm.sign σ).val = parity (liftLengths t.val swapped) := by
  obtain ⟨α,f,d,τ,y,hc,_,hy,hτ,hf,hs⟩ := realize_fiber (k:=k) t swapped
  let e : α ≃ Label := Fintype.equivOfCardEq
    (hc.trans ((characters t swapped).1.trans (Fintype.card_fin 7).symm))
  refine ⟨y ∘ e.symm,e.permCongr τ,⟨?_,?_⟩,fun m => (count_transfer e τ m).trans (hf m),?_⟩
  · rw [hy]
    exact Equiv.prod_comp e.symm (fun i => X-C (y i))
  · intro i
    simp [hτ]
  rw [Perm.sign_permCongr,hs]

end Cycles

end Septic.HasseWitt
