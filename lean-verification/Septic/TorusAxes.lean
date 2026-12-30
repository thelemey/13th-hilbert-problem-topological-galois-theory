import Septic.TorusDiagonalCost
import Septic.TorusRealize
import Septic.HasseChangeBasis

/-! Записка 57. §§2,4. Переход от диагональных координат к оценке для поля коэффициентов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {W : Weight n}

open Descent

def Axes (k : Type) [Field k] (W : Weight n) (r : ℕ) : Prop :=
  ∀ (M : Type) [Field M] [Algebra k M] [CharZero M] (z : Fin n → M)
    [IsGalois (W.base k z) M], AlgebraicIndependent k z →
    ∃ (y : Fin n → M) (p : Fin r → Fin n), generated k y = generated k z ∧
      Diagonal (W.base k z) y p

theorem Weight.image_mem (W : Weight n) (τ : Ω ≃ₐ[W.base k x] Ω)
    (hf : ∀ i, x i ∈ F) (z : Ω) (hz : z ∈ generated k x) : τ z ∈ F := by
  let f := (τ.restrictScalars k).toAlgHom
  have he : generated k x ≤ F.comap f := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change τ (x i) ∈ F
    obtain ⟨j,hj⟩ := W.root_image x τ i
    rw [hj]
    exact hf j
  exact he hz

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]

theorem Axes.normal (h : Axes k W r) (ha : AlgebraicIndependent k x) (hK : K = W.base k x)
    (hd : FiniteDimensional K Ω) (hg : IsGalois K Ω)
    (he : K ≤ E) (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    2 ^ (r-u.sum) ∣ extensionDegree K E := by
  subst K
  obtain ⟨y,p,hg',hu⟩ := h Ω x ha
  have hi : AlgebraicIndependent k y := HasseWitt.independent_generators ha fun i =>
    (show generated k x ≤ generated k y from hg'.ge) (inside k x i).property
  refine diagonal_cost he hr hi ((W.base_le k x).trans hg'.ge) ?_ hu
  intro τ i
  exact W.image_mem τ hf _ (hg'.le (inside k y (p i)).property)

end Septic.Torus
