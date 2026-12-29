import Septic.HasseBranchMinor

/-! Записка 55. §4. Базис из упорядоченных клиньев и обратная координатная карта без перехода к полю дробей. -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

namespace Branch

theorem wedge_ext {N : Type} [AddCommGroup N] [Module R N]
    {f g : Ext R ι r →ₗ[R] N} (h : ∀ I, f (standardWedge R I) = g (standardWedge R I)) :
    f = g := by
  apply exteriorPower.linearMap_ext
  apply (Pi.basisFun R ι).ext_alternating
  intro v hv
  obtain ⟨I,σ,rfl⟩ := sorted v hv
  change (f.compAlternatingMap (exteriorPower.ιMulti R r)) ((Pi.basisFun R ι ∘ select I) ∘ σ) =
    (g.compAlternatingMap (exteriorPower.ιMulti R r)) ((Pi.basisFun R ι ∘ select I) ∘ σ)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
  exact congrArg (σ.sign • ·) (h I)

noncomputable def collect (R : Type) [CommRing R] (ι : Type) [LinearOrder ι] [Fintype ι]
    (r : ℕ) : Ext R ι r →ₗ[R] (Subsets ι r → R) :=
  LinearMap.pi (minor R)

noncomputable def rebuild (R : Type) [CommRing R] (ι : Type) [LinearOrder ι] [Fintype ι]
    (r : ℕ) : (Subsets ι r → R) →ₗ[R] Ext R ι r where
  toFun c := ∑ I, c I • standardWedge R I
  map_add' c d := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c d := by simp only [Pi.smul_apply,smul_sum,RingHom.id_apply,smul_smul,smul_eq_mul]

noncomputable def coordinates (R : Type) [CommRing R] (ι : Type) [LinearOrder ι] [Fintype ι]
    (r : ℕ) : Ext R ι r ≃ₗ[R] (Subsets ι r → R) where
  __ := collect R ι r
  invFun := rebuild R ι r
  left_inv := by
    have hh : (rebuild R ι r).comp (collect R ι r) = LinearMap.id := by
      apply wedge_ext
      intro J
      change ∑ I, minor R I (standardWedge R J) • standardWedge R I = standardWedge R J
      rw [sum_eq_single J]
      · simp [minor_standard]
      · intro I _ h
        simp [minor_standard,h]
      simp
    exact fun x => DFunLike.congr_fun hh x
  right_inv c := by
    funext I
    change minor R I (∑ J, c J • standardWedge R J) = c I
    simp [map_sum,minor_standard]

theorem coordinates_wedge (v : Fin r → ι → R) (I : Subsets ι r) :
    coordinates R ι r (exteriorPower.ιMulti R r v) I =
      (Matrix.of fun a b => v b (select I a)).det := minor_apply I v


end Branch

end Septic.HasseWitt
