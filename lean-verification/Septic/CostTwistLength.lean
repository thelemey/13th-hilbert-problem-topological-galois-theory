import Septic.CostSectionBase
import Septic.CostTwistPoint
import Septic.CostTwistIdeal

/-! Записка 60. §4. Длина скрученного сечения над самим полем коэффициентов и его геометрическое расщепление. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {F : IntermediateField k M}
open MvPolynomial

open scoped Nat QuotientGroup TensorProduct

theorem poly_finrank {F M I : Type} [Field F] [Field M] [Algebra F M]
    {J : Ideal (MvPolynomial I F)} {K : Ideal (MvPolynomial I M)}
    (h : Ideal.map (MvPolynomial.map (algebraMap F M)) J = K) :
    Module.finrank F (MvPolynomial I F ⧸ J) = Module.finrank M (MvPolynomial I M ⧸ K) := by
  have he := (polyBase h).toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange] at he
  exact he

def SplitWithDegree (M : Type) [Field M] {F I : Type} [Field F] [Algebra F M]
    (J : Ideal (MvPolynomial I F)) (S : Type) (d : ℕ) : Prop :=
  FiniteDimensional F (MvPolynomial I F ⧸ J) ∧ Module.finrank F (MvPolynomial I F ⧸ J) = d ∧
    Nonempty ((M ⊗[F] (MvPolynomial I F ⧸ J)) ≃ₐ[M] (S → M))

theorem split_with_degree {F M I S : Type} [Field F] [Field M] [Algebra F M]
    {J : Ideal (MvPolynomial I F)} {K : Ideal (MvPolynomial I M)} {d : ℕ}
    (h : Ideal.map (MvPolynomial.map (algebraMap F M)) J = K)
    (hd : 0 < d) (he : Module.finrank M (MvPolynomial I M ⧸ K) = d)
    (f : (MvPolynomial I M ⧸ K) ≃ₐ[M] (S → M)) : SplitWithDegree M J S d := by
  have hh := (poly_finrank h).trans he
  exact ⟨Module.finite_of_finrank_pos (hh.symm ▸ hd),hh,⟨(polyBase h).trans f⟩⟩

theorem PermutesRoots.length [CharZero M] [IsAlgClosed M]
    {x : Fin (m+r) → M} {B : Fin (m+r) × Fin (m+1) → M}
    (hx : PermutesRoots F x) (hb : ∀ u, B u ∈ F) (hr : 0 < r)
    (hs : StandardPlaces r (twisted x B)) :
    ∃ J : Ideal (RootRing F (m+1)),
      Ideal.map (MvPolynomial.map (algebraMap F M)) J = sectionIdeal (twisted x B) ∧
      SplitWithDegree M J (PlanePoints (twisted x B)) (m !) := by
  obtain ⟨Q,_,hQ⟩ := hx.ideal hb
  obtain ⟨V,hV,hA⟩ := hs finSumFinEquiv
  haveI : Finite (PlanePoints (twisted x B)) := (standard_count hA hr).1
  let f := section_product (A:=twisted x B) fun _ ht => section_det hA hr ht
  exact ⟨_,hQ,split_with_degree hQ (Nat.factorial_pos m) (standard_length hA hr).2 f⟩

end Septic.Cost
