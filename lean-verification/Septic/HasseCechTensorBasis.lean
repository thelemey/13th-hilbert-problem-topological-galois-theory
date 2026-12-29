import Septic.HasseCechComplex

/-! Записка 55. §3. Тензор с пространством, снабжённым конечным базисом, и покоординатная формула. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

open scoped TensorProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def tensorCoordinates (E : Type) [AddCommGroup E] [Module k E]
    (e : D ≃ₗ[k] (ι → k)) : (E ⊗[k] D) ≃ₗ[k] (ι → E) :=
  (TensorProduct.congr (LinearEquiv.refl k E) e).trans
    ((TensorProduct.piRight k k E (fun _ : ι => k)).trans
      (LinearEquiv.piCongrRight (fun _ : ι => TensorProduct.rid k E)))

theorem tensor_coordinates (e : D ≃ₗ[k] (ι → k)) (x : E) (y : D) (i : ι) :
    tensorCoordinates E e (x ⊗ₜ[k] y) i = e y i • x := by
  simp [tensorCoordinates]


end Cech

end Septic.HasseWitt
