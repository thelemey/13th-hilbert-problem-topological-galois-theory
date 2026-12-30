import Septic.MotionsSmallRatio
import Septic.MotionsPrime
import Septic.MotionsReverse

/-! Записка 61. §§4,8. Степень первой функции и восстановление переменной с рациональной функцией. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}

namespace Family
variable [CharZero M] [IsAlgClosed Ω] (h : Family k n m f)
include h

theorem first_degree (hz : Transcendental M z) :
    finrank M⟮aeval z f / z^n⟯ M⟮aeval z f / z^n⟯⟮z⟯ = n := by
  have hd : f.reverse.natDegree = n := le_antisymm (f.reverse_natDegree_le.trans_eq h.degree)
    (le_natDegree_of_ne_zero (by rw [h.reverse_top];exact one_ne_zero))
  have hu : Transcendental M z⁻¹ := fun ha => hz (by simpa using ha.inv)
  have he := polynomial_degree hu (P:=f.reverse) (by rw [hd];exact h.pos.trans h.lt)
  rw [hd,reversed_input (show z ≠ 0 from fun e => hz (e.symm ▸ isAlgebraic_zero)),
    h.degree,inverse_adjoin] at he
  exact he

theorem rational_joint (hz : Transcendental M z) (hn : n.Prime) (hs : Distinct P Q)
    (hp : P.natDegree < n) (hq : Q.natDegree < n) :
    z ∈ M⟮aeval z f / z^n, aeval z P / aeval z Q⟯ := by
  let K := M⟮aeval z f / z^n⟯
  have hd : finrank K K⟮z⟯ = n := h.first_degree hz
  have hb := small_ratio (K:=K) hz hs (hp.trans_eq hd.symm) (hq.trans_eq hd.symm)
  have he := prime_generator (K:=K) (z:=z) (by rwa [hd])
    (div_mem (eval_mem K z P) (eval_mem K z Q)) hb
  rw [← adjoin_simple_adjoin_simple]
  exact (show z ∈ K⟮aeval z P / aeval z Q⟯ from by rw [he];exact mem_adjoin_simple_self K z)

end Family

end Septic.Motions
