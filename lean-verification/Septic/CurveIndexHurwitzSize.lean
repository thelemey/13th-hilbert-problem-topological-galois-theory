import Septic.CurveIndexHurwitzTables
import Septic.ThresholdFanoSize
import Septic.PriceSevenIndex

/-! Записка 04. §5. Порядок группы плоскости Фано равен 168, а число её разметок равно 30. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

theorem fano_transitive : IsPretransitive H Label := by
  let f (i : Label) : H := ⟨h0 i,mem_H (h0_mem i)⟩
  have he (i : Label) : f i • (0:Label) = i :=
    (show ∀ l, h0 l 0 = l by decide) i
  constructor
  intro i j
  refine ⟨f j * (f i)⁻¹,?_⟩
  have hh : (f i)⁻¹ • i = (0:Label) := (inv_smul_eq_iff.mpr (he _).symm)
  rw [mul_smul,hh,he]

theorem fano_proper : ¬ A7 ≤ H := by
  let t : Perm Label := swap 0 1 * swap 1 2
  have ht : t ∈ A7 := by
    apply mem_alternatingGroup.mpr
    unfold t
    rw [map_mul,sign_swap (by decide),sign_swap (by decide)]
    decide
  intro he
  have hv := mem_stabilizer_iff.mp (he ht)
  have hc := congrArg (fun r : Table => r.val 0 3) hv
  exact (by unfold t;decide : (t • base).val 0 3 ≠ base.val 0 3) hc

theorem fano_size : Nat.card H = 168 :=
  Price.transitive_large fano_transitive fano_proper ((by decide : 120 < 168).trans_le size_ge)

theorem fano_count : Nat.card Planes = 30 := by
  have he : Nat.card Planes * Nat.card H = 5040 := by
    rw [← Nat.card_prod,← perm_card]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup (Perm Label) base)
  rw [fano_size] at he
  omega

end Septic.CurveIndex
