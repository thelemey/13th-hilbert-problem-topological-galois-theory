import Septic.MonodromyPullback
import Septic.GenusForms

/-! Записка 53. Пространство совпавших форм как ядро разности двух линейных отображений. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}

noncomputable def forms (d : Derivation k M M) (u : M →ₐ[k] X) (s : M) :
    regularSpace d →ₗ[k] Ω[X⁄k] where
  toFun a := pull d u s a.val
  map_add' a b := by simp only [Submodule.coe_add,pull,add_div,map_add,add_smul]
  map_smul' c a := by
    change pull d u s (c • a.val) = c • pull d u s a.val
    rw [pull,pull,Algebra.smul_def,mul_div_assoc,map_mul,u.commutes,mul_smul,
      IsScalarTower.algebraMap_smul]

theorem forms_injective [CharZero X] (u : M →ₐ[k] X) (hs : Transcendental k s)
    (hd : d s ≠ 0) : Function.Injective (forms d u s) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  have he : a.val = 0 := by_contra (fun hn => pull_ne u hs hd hn ha)
  exact Subtype.ext he

noncomputable abbrev common (d : Derivation k M M) (u v : M →ₐ[k] X) (s : M) :=
  LinearMap.ker (forms d u s - forms d v s)

theorem common_basis [FiniteDimensional k (regularSpace d)] (u v : M →ₐ[k] X) (s : M) :
    ∃ f : Fin (finrank k (common d u v s)) → M,
      LinearIndependent k f ∧ (∀ i, RegularForm d (f i)) ∧
      ∀ i, pull d u s (f i) = pull d v s (f i) := by
  let W := common d u v s
  let B := finBasis k W
  let L := (regularSpace d).subtype.comp W.subtype
  have hi : Function.Injective L := fun _ _ he => Subtype.ext (Subtype.ext he)
  refine ⟨L ∘ B,B.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hi),
    fun i => (B i).val.property,fun i => ?_⟩
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (B i).property)

end Septic.Monodromy
