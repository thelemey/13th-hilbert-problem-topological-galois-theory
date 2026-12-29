import Septic.HasseCechParity

/-! Записка 55. §3. Изоморфизм со знаком и сумма двух подпространств неподвижных классов. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

namespace Symmetry

variable {A : Charts k E} {B : Charts k D} (R : Symmetry A) (S : Symmetry B)
    (T : B.Coh ≃ₗ[k] A.Coh)
    (ht : ∀ g : Perm Label, ∀ x, T (S.onCoh g x) = (g.sign : k) • R.onCoh g (T x))

include ht in
theorem twist_iff (y : B.Coh) : R.alternating (T y) ↔ S.fixed y := by
  constructor
  · intro h g
    apply T.injective
    rw [ht,h g]
    rcases Int.units_eq_one_or g.sign with hg|hg <;> simp [hg]
  intro h g
  have he := ht g y
  rw [h g] at he
  rcases Int.units_eq_one_or g.sign with hg|hg
  · simpa [hg] using he.symm
  simp [hg] at he ⊢
  simpa only [neg_neg] using (congrArg Neg.neg he).symm

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
    (i : U →ₗ[k] A.Coh) (j : V →ₗ[k] B.Coh)
    (hi : ∀ y, y ∈ LinearMap.range i ↔ R.fixed y)
    (hj : ∀ z, z ∈ LinearMap.range j ↔ S.fixed z)

def combine : U × V →ₗ[k] A.Coh := i.coprod (T.toLinearMap.comp j)

include ht hi hj

theorem combined_even (p : U × V) : R.even (combine T i j p) :=
  R.even_add ((hi _).mp ⟨p.1,rfl⟩) ((R.twist_iff S T ht _).mpr ((hj _).mp ⟨p.2,rfl⟩))

variable [CharP k 17]

theorem combined_range (x : A.Coh) : x ∈ LinearMap.range (combine T i j) ↔ R.even x := by
  constructor
  · rintro ⟨p,rfl⟩
    exact R.combined_even S T ht i j hi hj p
  intro hx
  obtain ⟨y,z,hy,hz,hx⟩ := R.split hx
  obtain ⟨u,hu⟩ := (hi y).mpr hy
  obtain ⟨v,hv⟩ := (hj (T.symm z)).mpr ((R.twist_iff S T ht _).mp (by simpa using hz))
  refine ⟨(u,v),?_⟩
  change i u + T (j v) = x
  rw [hu,hv,LinearEquiv.apply_symm_apply,hx]

theorem combined_injective (bi : Function.Injective i) (bj : Function.Injective j) :
    Function.Injective (combine T i j) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := R.disjoint ((hi (i u)).mp ⟨u,rfl⟩)
    ((R.twist_iff S T ht (j v)).mpr ((hj _).mp ⟨v,rfl⟩)) h
  exact Prod.ext (bi (hu.trans (map_zero i).symm))
    (bj (T.injective (hv.trans (by change 0 = T (j 0);rw [map_zero,map_zero]))))

end Symmetry


end Cech

end Septic.HasseWitt
