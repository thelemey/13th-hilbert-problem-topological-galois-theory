import Mathlib.Algebra.CharZero.Infinite
import Septic.TorusTransformField
import Septic.TorusGridBasis
import Septic.TorusUltraClosed

/-! Записка 57. §5. Над любой замкнутой на уровне d базой независимая подстановка в ультрастепени отражает расщепление. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

theorem unordered_map {M : Type} [Field M] [Algebra k M] (j : Ω →ₐ[k] M)
    (x : Fin n → Ω) : (unorderedField k x).map j = unorderedField k (j ∘ x) := by
  simpa only [trivial_base] using (trivialWeight n).base_map j x

namespace Ultra

theorem transform_test [CharZero Ω] [IsAlgClosed Ω] {K : IntermediateField k Ω}
    {d : ℕ} (hc : ClosedAt K d) (hk : unorderedField k x ≤ K) (hi : Function.Injective x) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : IsAlgClosed M)
      (B : IntermediateField k M) (y : Fin n → M),
      ClosedAt B d ∧ AlgebraicIndependent k y ∧ unorderedField k y ≤ B ∧
        ∀ i, y i ∈ B → x i ∈ K := by
  letI : CharZero k := RingHom.charZero (algebraMap k Ω)
  obtain ⟨U,t,ht,hb⟩ := grid_basis (k:=k) Ω (Fin n)
  let M := Ultra U Ω
  letI : CharZero M := (RingHom.charZero_iff (diagonal (M:=Ω) U).injective).mp inferInstance
  letI : IsScalarTower k Ω M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : Ω →ₐ[k] M := embed U
  let z := j ∘ x
  let B := power U K
  let y := transform z t
  have ha : AlgebraicIndependent Ω y := transform_independent hi ht
  have hy : AlgebraicIndependent k y :=
    AlgebraicIndependent.restrictScalars (algebraMap k Ω).injective ha
  have he : unorderedField k z ≤ B := by
    rw [show z = j ∘ x from rfl,← unordered_map]
    rintro _ ⟨a,ha,rfl⟩
    exact (mem_power U K a).mpr (hk ha)
  obtain ⟨hw,hf⟩ := transform_field he (j.injective.comp hi) (hb K) hy.injective
  exact ⟨M,inferInstance,inferInstance,closed U,B,y,closed_power U hc,hy,hw,
    fun i h => (mem_power U K (x i)).mp (hf i h)⟩

end Ultra

end Septic.Torus
