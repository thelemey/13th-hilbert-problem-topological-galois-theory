import Septic.HasseTableTwo
import Septic.HasseTableFour
import Septic.HasseEnumeration

/-! Записка 55. §4. Полнота обеих конкретных таблиц и строгий порядок показателей. -/
namespace Septic.HasseWitt


namespace Table2

theorem ordered : basisCheck false offsets subsets = true := by decide +kernel

noncomputable def enumeration : Fin 90 ≃ ↥(basisSet false) :=
  enumerate valid ordered rfl

end Table2

namespace Table4

theorem ordered : basisCheck true offsets subsets = true := by decide +kernel

noncomputable def enumeration : Fin 195 ≃ ↥(basisSet true) :=
  enumerate valid ordered rfl

end Table4

end Septic.HasseWitt
