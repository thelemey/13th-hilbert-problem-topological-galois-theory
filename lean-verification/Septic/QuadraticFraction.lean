import Septic.ContactValues

/-! Записка 51. Дробь степени два с ненулевым результантом. Два тождества Безу и формула разности. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]

structure DegreeTwo (k : Type) [Field k] where
  a : k
  b : k
  c : k
  d : k
  e : k
  f : k
  res : (a*e-b*d)*(b*f-c*e)-(a*f-c*d)^2 ≠ 0

namespace DegreeTwo
variable (R : DegreeTwo M)

def A := R.a*R.e-R.b*R.d
def B := R.a*R.f-R.c*R.d
def C := R.b*R.f-R.c*R.e
def det := R.A*R.C-R.B^2
def num (z : M) := R.a*z^2+R.b*z+R.c
def den (z : M) := R.d*z^2+R.e*z+R.f
def pol (u w : M) := R.A*u*w+R.B*(u+w)+R.C
def X (z : M) := R.a*R.den z-R.d*R.num z
def U (z : M) := R.b*R.den z-R.e*R.num z
def V (z : M) := R.c*R.den z-R.f*R.num z

theorem bezout (z : M) : R.det = R.A*R.U z+(R.A*z-R.B)*R.X z := by
  unfold det U X A B C den num
  ring

theorem bezout_rev (z : M) : R.det*z^3 = -R.C*(R.U z*z+R.V z)+R.B*(z*R.V z) := by
  unfold det U V A B C den num
  ring

theorem diff (u w : M) :
    R.num u*R.den w-R.num w*R.den u = (u-w)*R.pol u w := by
  unfold pol num den A B C
  ring

theorem pol_sub (u w z : M) : R.pol u w - R.pol u z = (w-z)*(R.A*u+R.B) := by
  unfold pol
  ring

theorem pol_swap (u w : M) : R.pol u w = R.pol w u := by unfold pol; ring

def map {N : Type} [Field N] (σ : M →+* N) : DegreeTwo N :=
  ⟨σ R.a,σ R.b,σ R.c,σ R.d,σ R.e,σ R.f,by
    simpa only [map_sub,map_mul,map_pow] using (map_ne_zero_iff σ σ.injective).mpr R.res⟩

def Matches (x t : Label → M) : Prop :=
  (∀ i, R.den (x i) ≠ 0) ∧ (∀ i, R.den (x i)*(t i)^2 = R.num (x i)) ∧
  Function.Injective (fun i => (t i)^2)

end DegreeTwo

end Septic.Parameters
