import Septic.QuarticSubstitution
import Septic.QuarticCheck29

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.A
open QuarticTraces (atA)
open QuarticCheck29 (shiftA)
open QuarticCheck53 (Poly)

def V : Poly := [419,146,507,158,711,560,85,744,433,576,771,195,640,732,748,297,787,819,811,35,489,296,260,376]
def W : Poly := [449,649,389,585,528,367,208,799,444,553,115,646,19,782,97,190,177,370,78,125,581,44,689,268]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid atA shiftA V W 2
      [525,469,608,263,755,78,56,183,485,540,188,319,751,817,555,356,315,407,463,405,158,251,21] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid atA shiftA V W 3
      [177,481,235,199,198,791,67,731,791,278,808,564,511,453,77,525,444,605,815,835,452,838,807,146,396,630,542,651,514,395,235,25,238,820,156,247,470,576,20,324,501,499,826,164,650,619] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid atA shiftA V W 4
      [289,646,338,221,180,182,60,536,320,312,38,225,67,548,787,6,443,62,558,739,821,380,255,454,401,438,815,624,573,675,354,36,471,764,174,224,381,398,45,37,679,232,648,190,303,142,200,480,469,375,661,562,0,472,96,68,648,352,470,18,230,366,395,5,442,34,377,231,146] = true := by
  decide +kernel

end Septic.QuarticSubstitution.A
