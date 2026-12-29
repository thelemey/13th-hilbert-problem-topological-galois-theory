import Septic.PointedPencil

/-! Записка 49, §6. Перенос обеих координат восьмой точки в нуль.
Коэффициент b равен производной по второй переменной в этой точке.
Производная a по первой переменной пока может обращаться в нуль. -/
namespace Septic.Diagram
variable {M : Type} [Field M]

structure Patch (M : Type) where
  a : M
  b : M
  c : M
  d : M
  e : M
  h : M
  i : M
  j : M

namespace Patch
variable {A : Form M} {r s : M}

def atOrigin (A : Form M) (r s : M) : Patch M :=
  ⟨alongX A r s,alongT A r s,quad (A 2) s,columnD A r 1+2*s*columnD A r 2,
    specialize A r 2,A 2 1+2*s*A 2 2,columnD A r 2,A 2 2⟩

def eqn (p : Patch M) (x y : M) :=
  p.a*x+p.c*x^2+(p.b+p.d*x+p.h*x^2)*y+(p.e+p.i*x+p.j*x^2)*y^2

def ord (p : Patch M) (x y : M) :=
  p.b+p.d*x+p.h*x^2+2*(p.e+p.i*x+p.j*x^2)*y

def branch (p : Patch M) : Quartic M :=
  ![p.b^2, 2*p.b*p.d-4*p.a*p.e, p.d^2+2*p.b*p.h-4*(p.a*p.i+p.c*p.e),
    2*p.d*p.h-4*(p.a*p.j+p.c*p.i), p.h^2-4*p.c*p.j]

theorem eqn_at (A : Form M) (r s x y : M) :
    (atOrigin A r s).eqn (x-r) (y-s) = atPair A x y - atPair A r s := by
  simp only [eqn,atOrigin,alongX_eq,alongT,atPair,specialize,quad,transpose,columnD]
  ring

theorem ord_at (A : Form M) (r s x y : M) :
    (atOrigin A r s).ord (x-r) (y-s) = alongT A x y := by
  simp only [ord,atOrigin,alongT,specialize,quad,transpose,columnD]
  ring

set_option maxHeartbeats 650000 in
theorem branch_at (ho : atPair A r s = 0) :
    (atOrigin A r s).branch = shiftQ (branchQuartic A) r := by
  funext n
  fin_cases n
  · change alongT A r s ^ 2 = quarticAt (branchQuartic A) r
    rw [cover_equation _ _ s,ho,mul_zero,sub_zero]
  · change 2*alongT A r s*(columnD A r 1+2*s*columnD A r 2) -
      4*alongX A r s*specialize A r 2 = quarticD (branchQuartic A) r
    rw [cover_derivative _ _ s,ho]
    ring
  · have he := ho
    simp [atPair,quad,specialize,transpose] at he
    simp [branch,atOrigin,alongX_eq,alongT,specialize,quad,transpose,columnD,shiftQ,
      branchQuartic,convolution]
    linear_combination 4*A 2 2*he
  · simp [branch,atOrigin,alongX_eq,alongT,specialize,quad,transpose,columnD,shiftQ,
      branchQuartic,convolution]
    ring
  · simp [branch,atOrigin,alongX_eq,alongT,specialize,quad,transpose,columnD,shiftQ,
      branchQuartic,convolution]
    ring

end Patch
end Septic.Diagram
