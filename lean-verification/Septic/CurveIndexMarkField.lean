import Septic.CurveIndexMarkFactor
import Septic.CurveIndexPencilDegree
import Septic.CoverDegree

/-! Записка 04. §4. Делимость степени любого упорядоченного накрытия на 5040. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
variable {a b : M} {i l : Label}

theorem pencil_subfield (hj : j = 1 ∨ j = 2) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) :
    ∃ t : labelField k z, (t : M) = s ∧ PencilModel k j t (labelIn k z) := by
  let L := labelField k z
  let u := labelIn k z
  let t := (u 0)^7 / (u 0+1)^j
  have he : L.val t = s := by
    unfold t
    rw [map_div₀,map_pow,map_pow,map_add,map_one]
    exact ((pencil_at hz 0).solve (by omega)).symm
  refine ⟨t,he,hj,fun ha => ht (he ▸ ha.algHom L.val),?_,labelIn_generate k z⟩
  apply Polynomial.map_injective L.val.toRingHom L.val.injective
  change (orderedPoly u).map L.val.toRingHom = _
  rw [ordered_map,pencil_map]
  change sevenPolynomial z = pencil j (L.val t)
  rwa [he]

theorem pencil_multiple [CharZero k] [CharZero M] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) :
    finrank k⟮s⟯ M = 5040 * finrank (labelField k z) M := by
  obtain ⟨t,he,m⟩ := pencil_subfield hj ht hz
  have hh := parameter_degree_mul (K:=M) k t
  change finrank k⟮t.val⟯ M = _ at hh
  rwa [he,m.degree] at hh

theorem modulus_lower [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hj : j = 1 ∨ j = 2)
    (he : orderedPoly z = sparse j a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : Transcendental k (modulus j a b)) :
    5040 ≤ finrank k⟮modulus j a b⟯ M := by
  letI := finite_parameter h.fg h.trdeg ht
  exact Nat.le_of_dvd finrank_pos ⟨_,pencil_multiple hj ht (marked_factor hj he ha hb ht)⟩

end Septic.CurveIndex
