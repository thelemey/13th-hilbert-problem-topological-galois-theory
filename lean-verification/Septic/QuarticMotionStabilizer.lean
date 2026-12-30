import Septic.QuarticMotionUnique
import Septic.QuarticMotionConjugate
import Septic.QuarticMotionDirection

/-! Записка 62. §4. Совпадение стабилизаторов нормированной скорости и подстановки. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

theorem stabilizer {e : Fin 3} (he : D (parameters (septic a b z) 3 e) = 1)
    (σ : M ≃ₐ[k] M) (ha : σ a = a) (hb : σ b = b) (hz : σ z = z) :
    (∀ i, σ (D (parameters (septic a b z) 3 i)) = D (parameters (septic a b z) 3 i)) ↔
      σ u = u ∧ σ v = v ∧ σ w = w := by
  let p := parameters (septic a b z) 3
  have hp := fix_parameters σ ha hb hz
  have hj : values x (quartic u v w) 1 ≠ values x (quartic u v w) 0 := hy.ne (by decide)
  have hD := flat_of_ratios hj hs
  have hE := conjugate_flat hx σ ha hb hz hD
  have eq (m : M) : σ.symm m = m ↔ σ m = m := by rw [AlgEquiv.symm_apply_eq,eq_comm]
  constructor
  · intro h
    have hh := Diagram.fixed_derivative hf.basis σ D hp h
    have hσ : Diagram.pullDerivative σ D = D := by
      apply Derivation.ext
      intro m
      change σ.symm (D (σ m)) = D m
      rw [← hh,AlgEquiv.symm_apply_apply]
    rw [hσ] at hE
    simpa only [eq] using unique_quartic hf hx hd hy hs hE
  rintro ⟨hu,hv,hw⟩
  rw [(eq u).mpr hu,(eq v).mpr hv,(eq w).mpr hw] at hE
  obtain ⟨c,hc⟩ := same_direction hf hx (quartic_degree ..) hj hd hD hE
  have hh (i : Fin 3) : σ.symm (D (p i)) = c * D (p i) := by
    have h := DFunLike.congr_fun hc (p i)
    change σ.symm (D (σ (p i))) = c * D (p i) at h
    rw [show σ (p i) = p i from hp i] at h
    exact h
  have hn := hh e
  rw [show D (p e) = 1 from he,map_one,mul_one] at hn
  intro i
  exact (eq (D (p i))).mp (by rw [hh,← hn,one_mul])

end Septic.QuarticMotion
