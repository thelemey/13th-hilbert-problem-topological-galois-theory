import Septic.QuarticSubstitution
import Septic.QuarticSeparable53

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.Nine
open QuarticTraces (at9)
open QuarticSeparable53 (h9)
open QuarticCheck53 (Poly)

def V : Poly := [26,4,6,9,47,11,15,35,25,12,34,10,51,10,29,0,33,41,26,27,33,34,10,38]
def W : Poly := [2,17,12,13,18,10,7,27,49,17,19,35,23,41,8,2,26,14,3,35,15,30,3,7]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid at9 h9 V W 2
      [35,5,32,19,35,18,12,24,33,22,43,40,30,3,17,47,48,36,43,41,38,50,1] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid at9 h9 V W 3
      [21,50,22,8,8,42,51,2,51,19,47,27,51,30,38,12,17,25,5,13,29,40,11,14,37,18,50,23,24,20,41,33,12,51,20,39,38,9,36,39,3,34,25,11,16,31] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid at9 h9 V W 4
      [16,40,36,30,29,35,1,10,16,17,44,12,23,30,18,43,52,6,14,43,0,51,12,7,42,12,14,52,20,21,6,47,15,9,35,30,11,43,27,52,46,37,29,7,43,4,25,26,49,0,26,28,15,16,37,20,41,30,40,4,26,35,21,31,18,1,3,50,31] = true := by
  decide +kernel

end Septic.QuarticSubstitution.Nine
