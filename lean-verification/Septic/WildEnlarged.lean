import Septic.WildModel
import Septic.WildFaithful
import Septic.FrobeniusStage

/-! Записка 56. §6. Условие P на произвольное эквивариантное вложение поля разложения. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {E L R M : Type} [Field E] [Field L] [Field R] [Field M]
    [Algebra E L] [Algebra R M] {π : A7 ≃* (L ≃ₐ[E] L)}
    {σ : A7 ≃* (M ≃ₐ[R] M)} {ι : L →+* M} {x : Label → L} {r : E}

def Equivariant (π : A7 ≃* (L ≃ₐ[E] L)) (σ : A7 ≃* (M ≃ₐ[R] M)) (ι : L →+* M) : Prop :=
  ∀ g z, σ g (ι z) = ι (π g z)

def Enlarged (π : A7 ≃* (L ≃ₐ[E] L)) (r : E) : Prop :=
  ∃ (R M : Type) (_ : Field R) (_ : Field M) (_ : Algebra R M) (_ : IsGalois R M)
    (σ : A7 ≃* (M ≃ₐ[R] M)) (ι : L →+* M) (V : ValuationSubring M) (k : Type)
    (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra k (Resid V)) (_ : CharP (Resid V) 17)
    (τ : A7 →* (Resid V ≃ₐ[k] Resid V)), Equivariant π σ ι ∧
    Reduces V (ι (algebraMap E L r)) 2 ∧ Model V σ.toMonoidHom τ ∧ Function.Injective τ

theorem Equivariant.fixed [IsGalois R M] (h : Equivariant π σ ι) (u : E) :
    ι (algebraMap E L u) ∈ Set.range (algebraMap R M) := by
  letI := Finite.of_equiv A7 σ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite R M
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro ν
  obtain ⟨g,rfl⟩ := σ.surjective ν
  rw [h,(π g).commutes]

theorem Equivariant.reflect [IsGalois E L] (h : Equivariant π σ ι) {w : L}
    (hw : ι w ∈ Set.range (algebraMap R M)) : w ∈ Set.range (algebraMap E L) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E L
  obtain ⟨u,hu⟩ := hw
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro ν
  obtain ⟨g,rfl⟩ := π.surjective ν
  apply ι.injective
  rw [← h,← hu,(σ g).commutes]

theorem Equivariant.one_root [IsGalois R M] (h : Equivariant π σ ι) {w z : L}
    (hw : w ∈ E⟮z⟯) : ι w ∈ R⟮ι z⟯ := by
  refine adjoin_induction E (p:=fun y _ => ι y ∈ R⟮ι z⟯) ?_ ?_ ?_ ?_ ?_ hw
  · rintro _ (rfl : _ = z)
    exact mem_adjoin_simple_self R _
  · intro a
    obtain ⟨u,hu⟩ := h.fixed a
    exact hu ▸ R⟮ι z⟯.algebraMap_mem u
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact mul_mem ha hb

end Septic.Wild
