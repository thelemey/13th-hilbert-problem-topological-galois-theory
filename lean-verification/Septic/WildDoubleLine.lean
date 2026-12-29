import Septic.WildDoubleExample
import Septic.HassePermuting
import Septic.FrobeniusModelDegree
import Septic.NinetyExistence

/-! Записка 56. §6. Существование контрпримера над рациональной прямой над любым алгебраически замкнутым полем характеристики 17. -/
namespace Septic.Wild
open Module IntermediateField Ninety Frobenius HasseWitt Polynomial
open scoped IntermediateField

theorem double_over {k K A : Type} [Field k] [Field K] [Field A]
    [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A] [IsAlgClosed A]
    [CharP K 17] [IsAlgClosed k] (h : CurveField k K) {t : K} (hs : SimplePoles k t) :
    ∃ (L : IntermediateField K A) (z : L),
      z^17-z = algebraMap K L (t^2) ∧ K⟮z⟯ = ⊤ ∧ CurveField k K ∧
      CurveField k L ∧ IsGalois K L ∧ finrank K L = 17 ∧ Failure k K L t := by
  have hn : (stepPoly (t^2)).degree ≠ 0 := by
    intro hz
    have hd := step_degree (t^2)
    rw [natDegree_eq_of_degree_eq_some hz] at hd
    contradiction
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero A _ hn
  let L := K⟮y⟯
  let z : L := ⟨y,mem_adjoin_simple_self K y⟩
  letI : CharP L 17 := charP_of_injective_algebraMap' K L 17
  have hz : z^17-z = algebraMap K L (t^2) := by
    apply L.val.injective
    rw [map_sub,map_pow]
    exact (step_eval y (t^2)).mp hy
  exact ⟨L,z,hz,generate K y,h,double_example h hs hz (generate K y)⟩

theorem simple_parameter {k M : Type} [Field k] [Field M] [Algebra k M] [IsAlgClosed k]
    [CharP M 17] {u : M} (hu : Transcendental k u) : SimplePoles k (parameter k u) := by
  letI : CharP k⟮u⟯ 17 := (algebraMap k⟮u⟯ M).charP (algebraMap k⟮u⟯ M).injective 17
  exact simple_line (simple_genus hu).1 (trans_parameter hu) (by rw [top_parameter,IntermediateField.finrank_top])

theorem double_line (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] :
    let A := Ambient k
    let K := k⟮coordinate k⟯
    let t := parameter k (coordinate k)
    ∃ (L : IntermediateField K A) (z : L),
      z^17-z = algebraMap K L (t^2) ∧ K⟮z⟯ = ⊤ ∧ CurveField k K ∧
      CurveField k L ∧ IsGalois K L ∧ finrank K L = 17 ∧ Failure k K L t := by
  intro A K t
  letI : CharP A 17 := charP_of_injective_algebraMap' k A 17
  letI : CharP K 17 := charP_of_injective_algebraMap' k K 17
  have ht := transcendental k
  have h : CurveField k K := (simple_genus ht).1
  exact double_over h (simple_parameter ht)

end Septic.Wild
