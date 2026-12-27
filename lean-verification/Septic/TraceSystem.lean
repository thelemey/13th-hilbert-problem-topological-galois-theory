import Septic.TraceBasis
import Mathlib.Data.Matrix.Mul

/-! Записка 42, §2. Матрица дифференцирования на бесследовой части.
Система линейна над константами, координаты берутся в E. -/
namespace Septic
open Module Matrix

variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra k A] [Algebra E A] {δ : Derivation k E E}

noncomputable def system (δ : Derivation k E E) (B : Matrix (Fin 6) (Fin 6) E) :
    (Fin 6 → E) →ₗ[constants δ] (Fin 6 → E) where
  toFun u := (δ ∘ u) + B *ᵥ u
  map_add' u v := by
    funext i
    simp only [mulVec_add,Pi.add_apply,Function.comp_apply,map_add]
    abel
  map_smul' c u := by
    change (δ ∘ (c • u)) + B *ᵥ (c • u) = c • ((δ ∘ u) + B *ᵥ u)
    rw [mulVec_smul,smul_add]
    congr 1
    funext i
    change δ ((c : E) * u i) = (c : E) * δ (u i)
    rw [δ.leibniz,show δ (c : E) = 0 from c.property,smul_zero,add_zero,smul_eq_mul]

theorem system_kernel (B : Matrix (Fin 6) (Fin 6) E) (u : Fin 6 → E) :
    u ∈ LinearMap.ker (system δ B) ↔ ∀ i, δ (u i) + ∑ j, B i j * u j = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  rfl

variable (v : Basis (Fin 6) E (TraceFree E A))

noncomputable def connection (w : Fin 6 → TraceFree E A) : Matrix (Fin 6) (Fin 6) E :=
  Matrix.of fun i j => v.equivFun (w j) i

theorem connection_mul (w : Fin 6 → TraceFree E A) (u : Fin 6 → E) :
    v.equivFun.symm (connection v w *ᵥ u) = ∑ j, u j • w j := by
  apply v.equivFun.injective
  rw [LinearEquiv.apply_symm_apply,map_sum]
  funext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

variable {d : Derivation k A A} (h : ExtendsDerivation δ d)
    {w : Fin 6 → TraceFree E A} (hw : ∀ i, (w i : A) = d (v i : A))

include h hw in
theorem system_formula (u : Fin 6 → E) :
    d (v.equivFun.symm u : A) = (v.equivFun.symm (system δ (connection v w) u) : A) := by
  change d ((TraceFree E A).subtype (v.equivFun.symm u)) =
    (TraceFree E A).subtype (v.equivFun.symm ((δ ∘ u) + connection v w *ᵥ u))
  rw [map_add,connection_mul, Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,
    map_add,map_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,Submodule.subtype_apply,Function.comp_apply,hw,Algebra.smul_def,
    d.leibniz,h _,Algebra.algebraMap_self_apply]
  ring

include h hw in
theorem system_solution (u : Fin 6 → E) :
    u ∈ LinearMap.ker (system δ (connection v w)) ↔ d (v.equivFun.symm u : A) = 0 := by
  rw [LinearMap.mem_ker,system_formula v h hw]
  exact ⟨fun he => by rw [he,map_zero]; rfl,fun he =>
    v.equivFun.symm.injective ((show v.equivFun.symm _ = 0 from Subtype.ext he).trans
      (map_zero v.equivFun.symm).symm)⟩

end Septic
