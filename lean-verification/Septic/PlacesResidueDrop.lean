import Septic.PlacesPatchOpen
import Septic.PlacesResidueBasis
import Septic.PriceDrop

/-! Записка 59. §3. Строгое убывание степени трансцендентности вычетов для нетривиального нормирования над константами. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

def Over (k : Type) [Field k] [Algebra k K] (V : ValuationSubring K) : Prop :=
  ∀ c : k, algebraMap k K c ∈ V

theorem residue_kernel (hn : V ≠ ⊤) : ¬ Function.Injective (IsLocalRing.residue V) := by
  obtain ⟨x,hx⟩ : ∃ x : K, x ∉ V := by
    by_contra! h
    exact hn (eq_top_iff.mpr fun x _ => h x)
  have he : x ≠ 0 := fun h => hx (h.symm ▸ V.zero_mem)
  have hz : Reduces V x⁻¹ 0 := zero_iff.mpr (Or.inr (by rwa [inv_inv]))
  obtain ⟨a,ha,hh⟩ := hz
  intro hi
  have ht : a = 0 := hi (hh.trans (map_zero _).symm)
  rw [ht,map_zero] at ha
  exact inv_ne_zero he ha.symm

theorem residue_drop (h : Over k V) (hn : V ≠ ⊤) (ht : Algebra.trdeg k K < ℵ₀) :
    Algebra.trdeg (residueOf k V) (Resid V) < Algebra.trdeg k K := by
  let i : k →+* V := (algebraMap k K).codRestrict V.toSubring h
  letI : Algebra k V := i.toAlgebra
  letI : Algebra k (Resid V) := ((IsLocalRing.residue V).comp i).toAlgebra
  let f : V →ₐ[k] K := ⟨V.subtype,fun _ => rfl⟩
  let g : V →ₐ[k] Resid V := ⟨IsLocalRing.residue V,fun _ => rfl⟩
  have hr := trdeg_le_of_injective f (show Function.Injective f from Subtype.val_injective)
  have hd := Price.strict_drop g residue_surjective (residue_kernel hn) (hr.trans_lt ht)
  let B := residueOf k V
  let j : k →+* B := (algebraMap k (Resid V)).codRestrict B.toSubring
    (fun c => show ∃ a : k, Reduces V (algebraMap k K a) _ from ⟨c,i c,rfl,rfl⟩)
  letI : Algebra k B := j.toAlgebra
  letI : IsScalarTower k B (Resid V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply lt_of_le_of_lt _ (hd.trans_le hr)
  rw [← trdeg_add_eq k B (A:=Resid V)]
  exact le_add_self

theorem low_of_nontrivial (h : Over k V) (hn : V ≠ ⊤) (ht : Algebra.trdeg k K ≤ 3) :
    Low k V :=
  (residue_drop h hn (ht.trans_lt (by simpa using nat_lt_aleph0 3))).trans_le ht

end Septic.Places
