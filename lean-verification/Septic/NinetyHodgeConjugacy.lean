import Septic.NinetyHodgeRepresentation

/-! Записка 52. §4. Сопряжение в S₇ и выбор половины по ориентированному семициклу. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

variable [CharZero k] {p : Perm Label}

omit [CharZero k] in
theorem next_sq (hs : s^2 = -7) (p : Perm Label) : (nextRoot p s)^2 = -7 := by
  unfold nextRoot
  split <;> simp [hs]

omit [CharZero k] in
theorem next_next (p : Perm Label) (s : k) : nextRoot p (nextRoot p s) = s := by
  unfold nextRoot
  split <;> simp

theorem conjugate_trace (hs : s^2 = -7) (hp : sign p = 1) (σ : Perm Label) :
    (action s (σ*p*σ⁻¹)).trace = (action (nextRoot σ s) p).trace := by
  have hh := stable_all σ s hs
  have hg := sends_even (next_sq hs σ) hp
  have hi := stable_all σ⁻¹ _ (next_sq hs σ)
  rw [← nextRoot_mul, mul_inv_cancel] at hi
  simp only [nextRoot,map_one,if_true] at hi
  have hu : Sends (nextRoot σ s) σ⁻¹ s := hi
  rw [(hh.mul hg).matrix,hh.matrix,Matrix.trace_mul_cycle,← hu.matrix,
    inv_mul_cancel,action_one,one_mul]

theorem power_trace (hs : s^2 = -7) {g : A7} (hp : sign p = 1)
    {σ : Perm Label} (he : σ*p*σ⁻¹ = g.val) (n : ℕ) :
    ((half hs g)^n).trace = (action (nextRoot σ s) (p^n)).trace := by
  rw [← map_pow]
  change (action s (g.val^n)).trace = _
  have hh : σ*p^n*σ⁻¹ = g.val^n := by
    change MulAut.conj σ (p^n) = _
    rw [map_pow]
    exact congrArg (· ^ n) he
  rw [← hh]
  exact conjugate_trace hs (by rw [map_pow,hp,one_pow]) σ

theorem power_identity (hs : s^2 = -7) {g : A7} {n : ℕ} (hg : orderOf g = n) :
    (half hs g)^n = 1 := by rw [← hg,← map_pow,pow_orderOf_eq_one,map_one]

end Hodge

end Septic.Ninety
