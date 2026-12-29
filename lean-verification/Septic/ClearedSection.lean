import Septic.CubicForms

/-! Записка 49, §6. Устранение знаменателей в ограничении второго
члена пучка. Старший член веса 12 исчезает благодаря восьмому нулю. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine
noncomputable section
variable {M R : Type} [Field M] [CommRing R] {W : WeierstrassCurve M}

def cleared (φ : M →+* R) (a : M) (P L : M[X]) (D N S : R) :=
  φ a * form φ 4 P D N + S * form φ 2 L D N

theorem cleared_mem {I : Ideal R} {D N S : R} (hD : D ∈ I) (hN : N ∈ I) (hS : S ∈ I^2)
    (φ : M →+* R) (a : M) (P L : M[X]) : cleared φ a P L D N S ∈ I^4 := by
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (form_mem hD hN _ _ _)) ?_
  have he := Ideal.mul_mem_mul hS (form_mem hD hN φ 2 L)
  rwa [← pow_add] at he

theorem cleared_map {B : Type} [CommRing B] (ψ : R →+* B) (φ : M →+* R)
    (a : M) (P L : M[X]) (D N S : R) :
    ψ (cleared φ a P L D N S) = cleared (ψ.comp φ) a P L (ψ D) (ψ N) (ψ S) := by
  simp only [cleared,map_add,map_mul,form_map,RingHom.comp_apply]

theorem cleared_eval {P L : M[X]} (hp : P.natDegree ≤ 4) (hl : L.natDegree ≤ 2)
    (a x v n : M) :
    cleared (RingHom.id M) a P L (x*n) n (a*v*n^2) = a*(P.eval x+v*L.eval x)*n^4 := by
  rw [cleared,form_value hp,form_value hl,RingHom.id_apply]
  ring

theorem cleared_bound {D N S : W.toAffine.CoordinateRing} {a e : M} {P L : M[X]}
    (hD : weight D ≤ 2) (hN : weight N ≤ 3) (hS : weight (S-scalar W e*N^2) ≤ 5)
    (h₀ : a*P.eval 0 + e*L.eval 0 = 0) :
    weight (cleared (scalar W) a P L D N S) ≤ 11 := by
  have he : cleared (scalar W) a P L D N S =
      scalar W a*(form (scalar W) 4 P D N - scalar W (P.eval 0)*N^4) +
      (S-scalar W e*N^2)*form (scalar W) 2 L D N +
      scalar W e*N^2*(form (scalar W) 2 L D N - scalar W (L.eval 0)*N^2) := by
    have hh := congrArg (scalar W) h₀
    rw [map_add,map_mul,map_mul,map_zero] at hh
    unfold cleared
    linear_combination N^4 * hh
  rw [he]
  exact weight_add (weight_add (weight_scale _ (form_tail hD hN 4 P))
    (weight_product hS (form_bound hD hN 2 L)))
    (weight_product (weight_scale _ (weight_power hN 2)) (form_tail hD hN 2 L))

end
end Septic.Cubic
