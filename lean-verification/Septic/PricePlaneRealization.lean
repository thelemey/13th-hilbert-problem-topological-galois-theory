import Septic.PricePlaneIcosaInvariant
import Septic.PricePlaneFanoInvariant
import Septic.PricePlaneIcosaAction
import Septic.PricePlaneFanoAction

/-! Записка 58. §§3–4. Восстановление двух линейных действий, сохраняющих уравнения. -/
namespace Septic.Price
open Module
namespace Plane
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t c : k}

variable [CharZero k] [CharZero M]

namespace Icosa

theorem realize (ht : Root rel t) :
    ∃ R : A →* Module.End k (Space k), Frame R ∧ Invariant M R 1 0 := by
  obtain ⟨f,he,hs⟩ := enumerate
  obtain ⟨R,hg,hi⟩ := correct.represent f he hs (fun i => lin t (cell i))
    (fun j => lin t (gens j)) (by change lin t (cell 0) = 1;rw [at_zero,lin_identity])
    (fun i j => lin_mul ht (products i j))
  exact ⟨R,frame_of_columns (t:=t) (hg 0) (hg 1),
    from_generators hi (preserves ht)⟩

end Icosa

namespace Fano

theorem realize (ht : Root rel t) :
    ∃ R : Binary.J →* Module.End k (Space k), Frame R ∧ Invariant M R 2 (3*(-1-t)) := by
  obtain ⟨f,he,hs⟩ := enumerate
  obtain ⟨R,hg,hi⟩ := correct.represent f he hs (fun i => lin t (cell i))
    (fun j => lin t (gens j)) (by change lin t (cell 0) = 1;rw [at_zero,lin_identity])
    (fun i j => lin_mul ht (products i j))
  exact ⟨R,frame_of_columns (t:=t) (hg 0) (hg 1),
    from_generators hi (preserves ht)⟩

end Fano

end Plane

end Septic.Price
