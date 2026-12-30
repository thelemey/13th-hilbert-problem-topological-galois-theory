import Septic.QuarticSubstitution
import Septic.QuarticCheck29

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.C
open QuarticTraces (atC)
open QuarticCheck29 (shiftC)
open QuarticCheck53 (Poly)

def V : Poly := [825,494,14,477,44,154,317,744,781,54,655,485,118,355,81,645,526,587,608,441,605,528,840,57]
def W : Poly := [768,533,273,701,586,338,701,393,763,292,434,617,425,550,10,103,351,515,832,473,175,102,544,7]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid atC shiftC V W 2
      [322,730,840,89,1,716,27,299,340,830,826,551,142,150,816,588,373,291,144,231,361,541,79] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid atC shiftC V W 3
      [525,104,786,431,749,298,67,383,182,17,431,825,163,598,164,380,502,431,525,777,481,751,749,755,19,282,484,796,456,250,119,373,325,820,127,102,122,286,368,672,66,93,275,396,534,271] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid atC shiftC V W 4
      [405,501,541,540,818,675,727,362,320,515,676,486,212,171,33,267,124,381,761,710,67,467,545,454,169,3,322,131,341,530,180,761,326,97,290,282,294,659,393,37,215,87,822,509,187,229,490,712,237,839,400,69,145,298,647,445,300,149,673,308,27,714,830,92,152,527,290,492,581] = true := by
  decide +kernel

end Septic.QuarticSubstitution.C
