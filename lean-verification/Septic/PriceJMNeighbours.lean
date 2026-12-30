import Septic.PriceJMProjection
import Septic.PriceJMWeights

/-! Записка 58. §8. Совпадение соседних собственных значений дало бы жорданову цепочку. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}

def Realized (s : ℕ → Module.End k V) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (ρ : H →* Module.End k V),
    ∀ i, ∃ g, ρ g = s i

theorem Weight.neighbours [CharZero k] (hw : Weight s n c)
    (h : Chain s n) (hr : Realized s) (hi : i+1 < n) : c i ≠ c (i+1) := by
  obtain ⟨H,hH,hF,ρ,hρ⟩ := hr
  obtain ⟨v,hn,hv⟩ := hw
  intro he
  refine no_chain ρ (T:=C s (i+1)) (w:=s i v) ?_ (hv.sum (by omega)) ?_ hn
  · intro P hP
    apply Commute.symm
    apply C_commutes
    intro j hj
    obtain ⟨g,hg⟩ := hρ j
    rw [← hg]
    exact (hP g (by rw [hg];exact h.central (by omega) hj)).symm
  rw [C_succ,LinearMap.add_apply,← Module.End.mul_apply,← (h.front hi).eq,
    Module.End.mul_apply,hv.sum (show i ≤ n by omega),map_smul,hv.left h hi,
    sum_range_succ,add_smul,he,add_sub_assoc]

end JM

end Septic.Price
