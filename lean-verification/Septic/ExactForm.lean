import Septic.FormsExt
import Septic.ExteriorDerivative
import Septic.AdditiveForm
import Mathlib.Tactic.FinCases

/-! Записка 40, §2. Внешняя производная Ω² → Ω³ в степени
трансцендентности три. Единственность даёт независимость от координат. -/
namespace Septic
open Module

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]

theorem exterior_derivative_unique (ht : Algebra.trdeg k M = 3) :
    ∃! D : Forms k M 2 →ₗ[k] Forms k M 3,
      ∀ a b c : M, D (a • wedge k ![b,c]) = wedge k ![a,b,c] := by
  obtain ⟨x,hx⟩ := finite_coordinates (n := 3) (by simpa using ht : Algebra.trdeg k M = ↑(3 : ℕ))
  obtain ⟨d,hd⟩ := coordinates_of_independent hx.1
  refine ⟨exteriorD x d,exteriorD_apply hx hd,fun D hD => ?_⟩
  apply forms_ext hx
  intro a y
  have he : y = ![y 0,y 1] := by funext i; fin_cases i <;> rfl
  rw [he,hD,exteriorD_apply hx hd]

noncomputable def deRhamTwo (ht : Algebra.trdeg k M = 3) :
    Forms k M 2 →ₗ[k] Forms k M 3 :=
  (exterior_derivative_unique ht).choose

theorem deRhamTwo_apply (ht : Algebra.trdeg k M = 3) (a b c : M) :
    deRhamTwo ht (a • wedge k ![b,c]) = wedge k ![a,b,c] :=
  (exterior_derivative_unique ht).choose_spec.1 a b c

theorem wedge_exact (ht : Algebra.trdeg k M = 3) (v : Fin 3 → M) :
    deRhamTwo ht (v 0 • wedge k ![v 1,v 2]) = wedge k v := by
  rw [deRhamTwo_apply]
  have he : ![v 0,v 1,v 2] = v := by funext i; fin_cases i <;> rfl
  rw [he]

theorem orbitForm_exact (ht : Algebra.trdeg k M = 3) {E A : Type} [Field E] [Field A]
    [Algebra E A] [Algebra E M] (σ : Fin 3 → A →ₐ[E] M) (y : A) :
    orbitForm k σ y ∈ LinearMap.range (deRhamTwo ht) :=
  ⟨_,wedge_exact ht (fun i => σ i y)⟩

end Septic
