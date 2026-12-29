import Septic.WildStageAction
import Septic.HasseRestrictPlace

/-! Записка 56. §6. Обратное вложение поля семи корней в реализацию текущего этапа и восстановление вычета √21. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {B E : IntermediateField K Ω} {r : K} {x : Label → Ω} {a b c : Ω}
variable {R M : Type} [Field R] [Field M] [Algebra R M]
    {j : M →+* Ω} {σ : A7 ≃* (M ≃ₐ[R] M)} {y : Label → M}
    {π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)}

theorem embedding (hπ : PermutesSeven π (labelIn E x))
    (hσ : PermutesSeven σ y) (hy : ∀ i, j (y i) = x i)
    (hE : ∀ u ∈ E, ∃ d : R, j (algebraMap R M d) = u) :
    ∃ ι : labelField E x →+* M, Equivariant π σ ι ∧ ∀ u, j (ι u) = u.val := by
  have ha (g : A7) := compare_labels j σ hσ hy (fun u : E => hE _ u.property) g (π g) (hπ g)
  obtain ⟨ι,hι⟩ := lift_subfield (k:=labelField E x) j (fun u => (ha 1 u).imp fun _ h => h.1)
  refine ⟨ι,fun g z => ?_,hι⟩
  obtain ⟨w,hw,he⟩ := ha g z
  apply j.injective
  rw [j.injective ((hι z).trans hw.symm),he,hι]
  rfl

theorem recover_root [CharZero M] {V : ValuationSubring M} [CharP (Resid V) 17] {u : M}
    (hu : Reduces V ((3+2*u)/9) 14) : Reduces V u 2 := by
  have hh := (((Reduces.ofNat V 9).mul hu).sub (Reduces.ofNat V 3)).div
    (Reduces.ofNat V 2) (two_ne _)
  have he : (9 * ((3+2*u)/9)-3)/2 = u := by ring
  have hf : (9 * (14 : Resid V)-3)/2 = 2 := by
    apply (div_eq_iff (two_ne _)).mpr
    linear_combination 7 * seventeen_eq_zero (Resid V)
  rwa [he,hf] at hh

end Septic.Wild
