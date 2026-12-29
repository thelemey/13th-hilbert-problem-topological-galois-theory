import Septic.HasseCechComplex

/-! Записка 55. §3. Выделение стандартных экземпляров факторпространства комплекса для конкретных внешних степеней. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

namespace Charts
variable (A : Charts k E)

scoped instance (priority := high) cohGroup : AddCommGroup A.Coh := inferInstance
scoped instance (priority := high) cohMonoid : AddCommMonoid A.Coh := inferInstance
scoped instance (priority := high) cohModule : Module k A.Coh := inferInstance

end Charts

end Cech

end Septic.HasseWitt
