import Septic.CurveIndexLinearBasis
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 04. §7, лемма 4. Интерполяционная матрица над произвольным конечным расширением Галуа. -/
namespace Septic.CurveIndex
open Finset Matrix Polynomial
open scoped Classical Matrix
variable {k E G I : Type} [Field k] [Field E] [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {R : G →* Matrix I I k} {u : E}

open IntermediateField
open scoped IntermediateField
variable {K : Type} [Field K] [Algebra k K] [Algebra K E] [IsScalarTower k K E]

theorem galois_basis [Infinite k] [IsGalois K E] [FiniteDimensional K E]
    (α : G ≃* (E ≃ₐ[K] E)) (R : G →* Matrix I I k) :
    ∃ V : Matrix I I E, IsUnit V.det ∧
      ∀ s i j, α s (V i j) = ∑ l, V i l * algebraMap k E (R s l j) := by
  let σ : G →* (E ≃ₐ[k] E) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  obtain ⟨u,hu⟩ := Field.exists_primitive_element K E
  have hi : Function.Injective (fun g => σ g u) := by
    intro g h he
    apply α.injective
    apply AlgEquiv.ext
    intro z
    have hz : z ∈ K⟮u⟯ := by rw [hu];trivial
    refine adjoin_induction K (p:=fun b _ => α g b = α h b) ?_ ?_ ?_ ?_ ?_ hz
    · rintro b (rfl : b = u)
      exact he
    · intro a;rw [(α g).commutes,(α h).commutes]
    · intro a b _ _ ha hb;rw [map_add,map_add,ha,hb]
    · intro a _ ha;rw [map_inv₀,map_inv₀,ha]
    · intro a b _ _ ha hb;rw [map_mul,map_mul,ha,hb]
  exact linear_basis (σ:=σ) (u:=u) hi R

end Septic.CurveIndex
