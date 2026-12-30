import Septic.QuarticSubstitution
import Septic.QuarticCheck29

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.B
open QuarticTraces (atB)
open QuarticCheck29 (shiftB)
open QuarticCheck53 (Poly)

def V : Poly := [535,146,681,738,653,589,665,338,230,373,104,572,31,94,110,297,787,819,28,673,141,354,463,492]
def W : Poly := [72,330,418,411,354,570,324,393,38,669,724,501,570,434,242,712,728,573,252,183,494,653,834,616]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid atB shiftB V W 2
      [496,498,347,408,407,20,201,212,79,685,739,493,26,759,265,501,141,581,289,173,825,744,311] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid atB shiftB V W 3
      [699,423,641,605,836,501,125,238,182,162,460,825,308,598,802,438,241,663,3,516,771,751,285,88,483,79,368,361,79,424,525,315,64,95,475,769,151,576,571,469,37,209,536,628,737,619] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid atB shiftB V W 4
      [260,95,280,772,296,617,756,217,813,834,589,196,415,316,613,557,820,642,529,188,386,786,429,512,517,90,467,276,370,588,412,94,384,358,522,543,700,833,683,269,12,493,213,422,158,606,26,132,179,288,110,359,580,182,473,300,648,149,354,685,172,569,714,353,297,701,174,811,59] = true := by
  decide +kernel

end Septic.QuarticSubstitution.B
