import Septic.LocalEquation
import Septic.HalfTangent

/-! Записка 49, §6. Если a ≠ 0, положим v = −c/a. На прямой y=0
вторая точка имеет обратную координату v. Случай v=0 допускается.
Центр проекции на кубике вычисляется без деления на v. -/
namespace Septic.Diagram.Patch
variable {M : Type} [Field M] {p : Patch M} {v : M}

def centerX (p : Patch M) (v : M) :=
  4*p.b^2*v^2+(4*p.b*p.d-4*p.a*p.e)*v+2*p.b*p.h

def offset (p : Patch M) (v : M) := 2*p.b*v+p.d

def centerY (p : Patch M) (v : M) :=
  p.b*p.branch 3-4*p.b*p.h*(p.b*v+p.d)+4*p.a*p.e*p.h+
    8*p.a*p.b*p.j-p.offset v*p.centerX v

set_option maxHeartbeats 600000 in
theorem center_on (hc : p.c = -p.a*v) :
    p.centerY v ^ 2 = Cubic.cubicRhs (pointed p.branch) (p.centerX v) := by
  simp [Cubic.cubicRhs,pointed,branch,centerX,centerY,offset,hc]
  ring

end Septic.Diagram.Patch
