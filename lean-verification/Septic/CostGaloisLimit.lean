import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Записка 60. §2. Поточечный предел автоморфизмов произвольного расширения Галуа вдоль ультрафильтра. -/
namespace Septic.Cost
open Polynomial Filter
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem finite_conjugates (K : Type) [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (x : Ω) : (Set.range fun g : Ω ≃ₐ[K] Ω => g x).Finite := by
  obtain ⟨p,hp,hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=K) x
  apply (Set.toFinite (p.rootSet Ω)).subset
  rintro _ ⟨g,rfl⟩
  exact mem_rootSet.mpr ⟨hp,by rw [aeval_algHom_apply,hx,map_zero]⟩

theorem galois_limit {ι : Type} (u : Ultrafilter ι) (s : ι → (Ω ≃ₐ[K] Ω)) :
    ∃ g : Ω ≃ₐ[K] Ω, ∀ x, ∀ᶠ i in (u : Filter ι), s i x = g x := by
  have hc (x : Ω) : ∃ t, ∀ᶠ i in (u : Filter ι), s i x = t := by
    have hh : (⋃ t ∈ Set.range (fun g : Ω ≃ₐ[K] Ω => g x), {i | s i x = t}) ∈ u := by
      apply Ultrafilter.mem_coe.mp
      exact Filter.univ_mem' fun i => Set.mem_iUnion₂.mpr ⟨s i x,⟨s i,rfl⟩,rfl⟩
    obtain ⟨t,_,ht⟩ := (Ultrafilter.finite_biUnion_mem_iff (finite_conjugates K x)).mp hh
    exact ⟨t,Ultrafilter.mem_coe.mpr ht⟩
  choose f hf using hc
  let a : Ω →ₐ[K] Ω := {
    toFun := f
    map_zero' := by obtain ⟨i,h⟩ := (hf 0).exists; rw [← h,map_zero]
    map_one' := by obtain ⟨i,h⟩ := (hf 1).exists; rw [← h,map_one]
    map_mul' := fun x y => by
      obtain ⟨i,h,hx,hy⟩ := ((hf (x*y)).and ((hf x).and (hf y))).exists
      rw [← h,← hx,← hy,map_mul]
    map_add' := fun x y => by
      obtain ⟨i,h,hx,hy⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
      rw [← h,← hx,← hy,map_add]
    commutes' := fun x => by
      obtain ⟨i,h⟩ := (hf (algebraMap K Ω x)).exists
      exact h.symm.trans ((s i).commutes x) }
  exact ⟨AlgEquiv.ofBijective a (AlgHom.normal_bijective K Ω Ω a),hf⟩

end Septic.Cost
