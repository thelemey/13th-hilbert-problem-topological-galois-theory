import Septic.HasseCechTensorAction
import Septic.HasseCechAveraging

/-! Записка 55. §3. Включение инвариантных коцепей и критерий тривиальности их классов. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open scoped Charts
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

noncomputable def sym (four : Bool) : Symmetry (vectors k t four) where
  op := actLinear σ four
  preserves := group_respects σ four
  unit := action_one m σ hσ
  product := action_mul m σ hσ

omit [CharP k 17] in
theorem sections_smul (c : k) (p : Chains k four) :
    sections m (c • p) = c • sections m p := by
  apply (powerCoordinates m.roots.inj four).injective
  funext I
  change coefficient z I _ = coefficient z I _
  rw [← IsScalarTower.algebraMap_smul M c (sections m p),LinearMap.map_smul,
    section_coeff,section_coeff,Pi.smul_apply,LaurentPolynomial.smul_eq_C_mul,
    map_mul,realize_C,smul_eq_mul]

variable [IsAlgClosed k]

noncomputable def toOverlap (four : Bool) :
    Chains k four →ₗ[k] (vectors k t four).overlap where
  toFun p := ⟨sections m p,((on_overlap_vectors σ).mp (sections_overlap m σ hσ p)).2⟩
  map_add' p q := Subtype.ext (sections_add m p q)
  map_smul' c p := Subtype.ext (sections_smul m c p)

noncomputable def vectorClass (four : Bool) :
    Chains k four →ₗ[k] (vectors k t four).Coh :=
  (vectors k t four).classOf.comp (toOverlap m σ hσ four)

theorem vector_zero (p : Chains k four) :
    vectorClass m σ hσ four p = 0 ↔ read k four p = 0 := by
  rw [exact_at_chains m σ hσ]
  constructor
  · intro h
    obtain ⟨y,u,hy,hl,hu,hr,he⟩ := (sym m σ hσ four).boundary_lift
      (toOverlap m σ hσ four p) (sections_overlap m σ hσ p).1 h
    exact ⟨y,u,(on_left_vectors σ).mpr ⟨hy,hl⟩,(on_right_vectors σ).mpr ⟨hu,hr⟩,he⟩
  rintro ⟨y,u,hy,hu,he⟩
  exact ((vectors k t four).zero_iff (toOverlap m σ hσ four p)).mpr
    ⟨y,((on_left_vectors σ).mp hy).2,u,((on_right_vectors σ).mp hu).2,he.symm⟩


end Cech

end Septic.HasseWitt
