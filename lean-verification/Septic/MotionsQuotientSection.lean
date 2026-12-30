import Septic.MotionsModelSection
import Septic.MotionsStableModel

/-! Записка 61. §6. Достижение нижней границы с продолжением действия посредством полного прообраза на проективном факторе. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k E H : Type} [Field k] [Field E] [Group H] [Algebra k E]
    {σ : H →* (E ≃ₐ[k] E)} {n m d : ℕ} {x : Fin n → E} {f : E[X]}

set_option maxHeartbeats 1000000 in
theorem Family.quotient_section [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite H]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k) (hE : (⊤ : IntermediateField k E).FG)
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hs : ∀ g l, ∃ u, σ g (x l) = x u)
    (hd : 0 < d) (hl : d+1 < n) (hr : n-1-d ≤ m) : ExactSection σ x d := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  letI : Algebra ℚ E := ((algebraMap k E).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨G,hg,_⟩ := root_permutations hi hs
  obtain ⟨S,hS,hm,he,ht⟩ := stable_model σ hE (Set.finite_range x)
  obtain ⟨F,_,_,_,_,_,u,hu,ha⟩ := countable_constants hk hS
  letI : CharZero F := RingHom.charZero (algebraMap F k)
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨e,T,B,hq⟩ := projective_quotient F G i
  cases d with
  | zero => omega
  | succ d => exact hq.model_section h hi hx hr hl hm he ht hg hu ha

end Septic.Motions
