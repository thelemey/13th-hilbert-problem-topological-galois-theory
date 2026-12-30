import Septic.MotionsEstimate
import Septic.MotionsLinear
import Septic.MotionsInjective

/-! Записка 61. Теорема 1. Нижняя граница аффинного ранга после произвольного алгебраического расширения. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
variable [CharZero M]

noncomputable def motion (k : Type) [Field k] [Algebra k M] (f : M[X]) (x : Fin n → M)
    (P : M[X]) : directions k (values x P) →ₗ[M] M[X] :=
  (linearFlow k n f P).comp (directions k (values x P)).subtype

namespace Family
variable (h : Family k n m f)
include h

theorem motion_injective (x : Fin n → M) (hp : 0 < P.natDegree) :
    Function.Injective (motion k f x P) := by
  apply (injective_iff_map_eq_zero _).mpr
  exact fun D hd => Subtype.ext (h.kernel hp (D:=D.val) hd)

omit [CharZero M] in
theorem motion_divides (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (P : M[X]) (D : directions k (values x P)) : f ∣ motion k f x P D := by
  apply h.divides (P:=P) (D:=D.val) hi hx
  exact fun i => congrFun (LinearMap.mem_ker.mp D.property) i

theorem motion_quotient (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) :
    ∃ Q : directions k (values x P) →ₗ[M] degreeLT M (m+P.natDegree+1-n),
      Function.Injective Q ∧ ∀ D, flow D.val n f P = f * (Q D).val :=
  linear_quotient h.monic.ne_zero h.degree (fun D => h.flow_bound D.val P)
    (h.motion_divides hi hx P) (h.motion_injective x hp)

theorem lower (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) :
    min m (n-1-P.natDegree) ≤ rank k (values x P) :=
  (h.estimate (motion k f x P) (fun D => h.flow_bound D.val P)
    (h.motion_divides hi hx P) (h.motion_injective x hp)).1

theorem theorem_one (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) (hj : values x P j ≠ values x P i) :
    min m (n-1-P.natDegree) ≤ affRank k (values x P) i j ∧
    affRank k (values x P) i j ≤ rank k (values x P) ∧ rank k (values x P) ≤ m := by
  have ht := h.lower hi hx (P:=normalize x P i j) (by rwa [normalize_degree hj])
  rw [normalize_values,normalize_degree hj] at ht
  exact ⟨ht,aff_le _ _ _ _,h.rank_le _⟩

end Family

end Septic.Motions
