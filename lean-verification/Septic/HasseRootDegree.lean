import Septic.HasseZeros
import Septic.FrobeniusSmallDegree

/-! Записка 55. §2. Семь листов следуют из подсчёта полюсов. Любое поле кривой с одним корнем имеет степень не менее семи над k(t). -/
namespace Septic.HasseWitt
open Finset Frobenius
open scoped Classical WithZero
variable {M : Type} [Field M] {t x : M} {v : Valuation M ℤᵐ⁰}
    (hx : f t t (t^6) x = 0)
open Module IntermediateField
open scoped IntermediateField
variable {k : Type} [Field k] [IsAlgClosed k] [CharP M 17] [Algebra k M]
    (h : CurveField k M) (ht : Transcendental k t)

include hx h ht

theorem root_moves : Transcendental k x := by
  obtain ⟨v,hv,hp⟩ := Frobenius.pole_exists h ht
  apply hv.transcendental
  rcases at_infinity hx hp with he|he
  · exact (order_of_pole v (he.symm ▸ hp : 1 < v x)).ne
  exact ((order_pos _ (root_ne_zero hx)).mpr he.1).ne'

theorem root_zero : ∃ v, CurvePlace k v ∧ v x < 1 := by
  obtain ⟨v,hv,hh⟩ := Frobenius.pole_exists h (inverse_transcendental (root_moves hx h ht))
  have ho := order_of_pole v hh
  rw [inv_order] at ho
  exact ⟨v,hv,(order_pos v (root_ne_zero hx)).mp (by omega)⟩

theorem six_lower : 6 ≤ finrank k⟮x⟯ M := by
  obtain ⟨v,hv,hz⟩ := root_zero hx h ht
  have hh := index_le h (root_moves hx h ht) hv hz
  have hl := zero_lower hx hz
  omega

theorem extra_pole : finrank k⟮x⟯ M < finrank k⟮t⟯ M := by
  obtain ⟨v,hv,hz⟩ := root_zero hx h ht
  obtain ⟨S,hs,hh⟩ := divisor_degree h (inverse_transcendental (root_moves hx h ht))
  have hx' := root_ne_zero hx
  have ht' : t ≠ 0 := by rintro rfl;exact ht isAlgebraic_zero
  have poles (u) (hu : u ∈ S) : CurvePlace k u ∧ u t⁻¹ < 1 ∧
      placeOrder u x⁻¹ = placeOrder u t⁻¹ := by
    obtain ⟨hu,hy⟩ := (hs u).mp hu
    have ho := (order_pos _ (inv_ne_zero hx')).mpr hy
    rw [inv_order,neg_pos,order_neg _ hx'] at ho
    obtain ⟨hp,he⟩ := pole_equal hx ho
    refine ⟨hu,?_,by rw [inv_order,inv_order,he]⟩
    rwa [← order_pos _ (inv_ne_zero ht'),inv_order,neg_pos,order_neg _ ht']
  have hv' : v t⁻¹ < 1 := by
    rw [← order_pos _ (inv_ne_zero ht'),inv_order,neg_pos,order_neg _ ht']
    exact parameter_pole hx hz
  have hnot : v ∉ S := by
    intro he
    have hu := (order_pos _ (inv_ne_zero hx')).mpr ((hs v).mp he).2
    rw [inv_order] at hu
    have hl := zero_lower hx hz
    omega
  have hb := order_sum_bound h (inverse_transcendental ht) (S:=insert v S) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hv,hv'⟩
    exact ⟨(poles u hu).1,(poles u hu).2.1⟩)
  rw [sum_insert hnot,← sum_congr rfl (fun u hu => (poles u hu).2.2),hh,inverse_parameter] at hb
  rw [inverse_parameter] at hb
  have hp := (order_pos v (inv_ne_zero ht')).mpr hv'
  omega

theorem seven_lower : 7 ≤ finrank k⟮t⟯ M :=
  lt_of_le_of_lt (six_lower hx h ht) (extra_pole hx h ht)

end Septic.HasseWitt
