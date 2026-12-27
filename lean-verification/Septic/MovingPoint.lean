import Septic.MovingPole
import Septic.PolePolynomial

/-! Записка 44, лемма 3. Только конечное число положений подвижной
точки дают гамильтонову конфигурацию. Разрешены также два неподвижных корня. -/
namespace Septic
open Polynomial Finset
variable {M : Type} [Field M] [CharZero M] {s : Finset Label} {x : Label → M} {z v : M}

theorem moving_root (hz : ∀ i ∈ s, z-x i ≠ 0)
    (h : Centered (repeated s (fun i => (z-x i)⁻¹) (z-v)⁻¹)) :
    IsRoot (polePolynomial s x) z := by
  let q := eval z (pointsPolynomial s x)
  have he (i : Label) (hi : i ∈ s) : q*(z-x i)⁻¹ = eval z (deleted s x i) := by
    simp only [q,deleted,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    rw [← prod_erase_mul s (fun j => z-x j) hi,mul_assoc,mul_inv_cancel₀ (hz i hi),mul_one]
  have hc := h.scale q
  rw [repeated_map s _ _ (fun t => q*t)] at hc
  have ha : repeated s (fun i => q*(z-x i)⁻¹) (q*(z-v)⁻¹) =
      repeated s (fun i => eval z (deleted s x i)) (q*(z-v)⁻¹) := by
    funext i
    by_cases hi : i ∈ s
    · simp [repeated,hi,he i hi]
    · simp [repeated,hi]
  rw [ha] at hc
  rw [IsRoot,pole_evaluation]
  exact (repeated_conditions hc).2

theorem finite_moving_point (hs : 2 ≤ s.card) (hr : s.card ≤ 6) (hx : Set.InjOn x ↑s) :
    Set.Finite {v | Hamiltonian (repeated s x v)} := by
  have h₁ : 0 < s.card := by omega
  have h₂ : 0 < sᶜ.card := by
    rw [card_compl,show Fintype.card Label = 7 from rfl]; omega
  let S (z : M) := {v | Centered (repeated s (fun i => (z-x i)⁻¹) (z-v)⁻¹)}
  have hf (z : M) : (S z).Finite := by
    have hi : Function.Injective (fun t : M => (z-t)⁻¹) :=
      fun _ _ h => sub_right_inj.mp (inv_injective h)
    exact (finite_centered h₁ h₂ (fun i => (z-x i)⁻¹)).preimage hi.injOn
  have hh := (finite_setOf_isRoot (polePolynomial_ne_zero hs hx)).biUnion
    (t := S) (fun z _ => hf z)
  refine ((finite_centered h₁ h₂ x).union hh).subset ?_
  intro v hv
  rcases moving_pole hv with hc|⟨z,hz,hc⟩
  · exact .inl hc
  · exact .inr (Set.mem_iUnion₂.mpr ⟨z,moving_root hz hc,hc⟩)

end Septic
