import Septic.QuarticSubstitution
import Septic.QuarticCheck29

/-! Записка 63, §§2–5. Три точных тождества в одномерном
представлении фактор-алгебры. Деление при проверке не используется. -/
namespace Septic.QuarticSubstitution.Base
open QuarticTraces (atBase)
open QuarticCheck29 (base)
open QuarticCheck53 (Poly)

def V : Poly := [593,146,826,506,247,589,375,657,781,199,771,137,466,7,23,413,787,297,28,470,489,325,260,202]
def W : Poly := [710,301,128,759,267,831,34,567,9,147,811,8,19,202,358,480,670,196,426,212,407,653,776,355]

set_option maxHeartbeats 4000000 in
theorem trace2 :
    valid atBase base V W 2
      [3,179,202,118,262,484,694,792,253,308,797,522,838,353,439,443,518,436,260,173,825,280,717] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace3 :
    valid atBase base V W 3
      [3,539,641,431,807,472,763,325,182,539,721,13,105,337,251,61,734,286,699,835,162,635,633,523,48,630,629,564,746,105,119,547,209,8,156,392,354,460,78,614,762,499,333,396,766,764] = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem trace4 :
    valid atBase base V W 4
      [608,820,773,163,93,356,118,565,117,283,154,689,444,635,4,180,791,497,123,275,763,61,52,512,749,32,148,566,22,559,702,616,529,532,203,195,323,775,16,588,737,435,271,45,419,780,635,132,237,810,719,359,58,588,183,445,358,671,818,76,259,830,337,150,761,63,464,492,465] = true := by
  decide +kernel

end Septic.QuarticSubstitution.Base
