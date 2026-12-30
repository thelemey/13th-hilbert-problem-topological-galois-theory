import Septic.QuarticMotionFinitePoint
import Mathlib.Tactic.Ring

/-! Записка 62. §8. Однородная часть функции в карте раздувания. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}

def pieces (I : Ideal A) (R : IntermediateField k M) (h : M) (n : ℕ) : Submodule k A where
  carrier := {x | ∃ a : R, ∃ z ∈ I^(n+1), (x : M) = h^n * (a : M) + (z : M)}
  zero_mem' := ⟨0,0,zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨a,z,hz,hx⟩ ⟨b,w,hw,hy⟩
    refine ⟨a+b,z+w,add_mem hz hw,?_⟩
    change (x : M) + y = h^n * ((a : M) + b) + ((z : M) + w)
    rw [hx,hy,mul_add,add_add_add_comm]
  smul_mem' := by
    rintro c x ⟨a,z,hz,hx⟩
    refine ⟨c • a,c • z,(I^(n+1) : Ideal A).smul_of_tower_mem c hz,?_⟩
    change c • (x : M) = h^n * (c • (a : M)) + c • (z : M)
    rw [hx,smul_add,mul_smul_comm]

theorem piece_mul (hx : x ∈ I^m) (hy : y ∈ I^n)
    (hu : x ∈ pieces I R h m) (hv : y ∈ pieces I R h n) :
    x*y ∈ pieces I R h (m+n) := by
  obtain ⟨a,z,hz,he⟩ := hu
  obtain ⟨b,w,hw,hf⟩ := hv
  have ha : (x-z)*w ∈ I^(m+n+1) := by
    rw [add_assoc,pow_add]
    exact Ideal.mul_mem_mul (sub_mem hx (Ideal.pow_le_pow_right (Nat.le_succ m) hz)) hw
  have hb : z*y ∈ I^(m+n+1) := by
    rw [add_right_comm,pow_add]
    exact Ideal.mul_mem_mul hz hy
  refine ⟨a*b,(x-z)*w+z*y,add_mem ha hb,?_⟩
  change (x : M) * y = h^(m+n) * ((a : M)*b) + (((x : M)-z)*w+(z : M)*y)
  rw [he,hf,pow_add]
  ring

end Septic.QuarticMotion
