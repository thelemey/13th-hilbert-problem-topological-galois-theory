import Septic.QuarticSubstitution
import Septic.QuarticSeparable53

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.Five
open QuarticTraces (at5)
open QuarticSeparable53 (h5)
open QuarticCheck53 (Poly)

def V : Poly := [23,9,3,33,16,37,40,17,50,26,48,21,20,28,9,22,5,30,48,32,10,38,48,50]
def W : Poly := [0,20,0,52,31,6,30,24,16,4,20,43,24,50,47,3,26,17,14,29,5,25,24,36]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid at5 h5 V W 2
      [2,21,29,38,29,27,17,33,18,52,39,0,52,46,35,18,25,33,39,30,23,9,17] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid at5 h5 V W 3
      [51,49,42,46,41,7,51,12,43,18,39,6,51,18,12,44,46,48,3,3,9,49,7,21,15,30,26,49,49,32,26,22,23,46,13,5,10,21,7,51,29,36,19,2,12,10] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid at5 h5 V W 4
      [4,17,25,22,41,20,1,37,29,31,51,23,41,37,33,3,12,49,42,4,37,16,43,26,51,15,14,1,25,47,24,1,21,3,9,0,52,5,7,40,29,31,7,14,39,16,17,33,20,2,23,5,20,29,20,14,41,40,44,1,45,26,24,48,19,6,13,43,42] = true := by
  decide +kernel

end Septic.QuarticSubstitution.Five
