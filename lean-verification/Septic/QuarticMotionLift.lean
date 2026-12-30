import Septic.QuarticMotionConjugate
import Septic.RangeBasis

/-! Записка 62. §§2,4. Совместное продолжение размеченных данных и направления при алгебраическом расширении. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [Algebra.IsAlgebraic M N] {E : Derivation k N N}

theorem lift_data (hE : ExtendsDerivation D E) :
    let j := algebraMap M N
    Family k 7 3 (septic (j a) (j b) (j z)) ∧ RootLabels (j a) (j b) (j z) (j ∘ x) ∧
    E ≠ 0 ∧ Function.Injective (values (j ∘ x) (quartic (j u) (j v) (j w))) ∧
    (∀ l, E (normed (values (j ∘ x) (quartic (j u) (j v) (j w))) 0 1 l) = 0) ∧
    (∀ i, E (parameters (septic (j a) (j b) (j z)) 3 i) =
      j (D (parameters (septic a b z) 3 i))) := by
  let j := algebraMap M N
  have he : (septic a b z).map j = septic (j a) (j b) (j z) := by simp [septic]
  have hv : values (j ∘ x) (quartic (j u) (j v) (j w)) = j ∘ values x (quartic u v w) :=
    funext fun l => (quartic_map j (x l)).symm
  refine ⟨he ▸ hf.lift (A:=N),hx.map j,hE.ne_zero hd,?_,?_,?_⟩
  · rw [hv]
    exact j.injective.comp hy
  · intro l
    have hh := hE (normed (values x (quartic u v w)) 0 1 l)
    rw [hs,map_zero] at hh
    rw [hv]
    simpa only [j,normed,Function.comp_apply,map_div₀,map_sub] using hh
  intro i
  rw [← he,parameters,coeff_map]
  exact hE _

end Septic.QuarticMotion
