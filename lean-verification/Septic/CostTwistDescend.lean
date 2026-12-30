import Septic.CostTwistForms

/-! Записка 60. §4. Уравнения скрученного конуса и сечения имеют коэффициенты в поле определения. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {F : IntermediateField k M}
open MvPolynomial

def PermutesRoots (F : IntermediateField k M) (x : Fin n → M) : Prop :=
  ∀ σ : M ≃ₐ[F] M, ∃ g : Equiv.Perm (Fin n), ∀ i, σ (x i) = x (g i)

noncomputable def rootForm (x : Fin n → M) (i : Fin n) : RootRing M n :=
  ∑ l : Fin n, C (x i ^ l.val) * X l

theorem eval_root_form (x v : Fin n → M) (i) :
    aeval v (rootForm x i) = rootChange x v i := by
  simp [rootForm,root_change_apply]

theorem root_form_section (x : Fin n → M) (B : Fin n × Fin (m+1) → M) (i) :
    aeval (linearRow B) (rootForm x i) = linearRow (twisted x B) i := by
  simp only [rootForm,linearRow,twisted,map_sum,map_mul,aeval_C,aeval_X,
    algebraMap_eq,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

variable [CharZero M] [IsAlgClosed M]

theorem PermutesRoots.cone (hx : PermutesRoots F x) (d : ℕ) :
    ∃ Q : RootRing F n, MvPolynomial.map (algebraMap F M) Q =
      aeval (rootForm x) (esymm (Fin n) M d) := by
  apply descend_forms
  intro σ
  obtain ⟨g,hg⟩ := hx σ
  refine ⟨g,fun i => ?_⟩
  have he (i) : σ.toRingEquiv.toRingHom (x i) = x (g i) := hg i
  simp only [rootForm,map_sum,map_mul,map_C,map_pow,map_X,he]

theorem PermutesRoots.slice (hx : PermutesRoots F x) (hb : ∀ u, B u ∈ F) (d : ℕ) :
    ∃ Q : RootRing F (m+1), MvPolynomial.map (algebraMap F M) Q =
      aeval (linearRow (twisted x B)) (esymm (Fin n) M d) := by
  apply descend_forms
  intro σ
  obtain ⟨g,hg⟩ := hx σ
  refine ⟨g,fun i => ?_⟩
  have he (u) : σ.toRingEquiv.toRingHom (B u) = B u := σ.commutes (⟨_,hb u⟩ : F)
  simp only [linearRow,map_sum,map_mul,map_C,map_X,twist_action (σ:=σ.toRingEquiv.toRingHom) hg he]

end Septic.Cost
