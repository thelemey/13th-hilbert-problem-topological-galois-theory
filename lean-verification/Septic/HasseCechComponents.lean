import Septic.HasseCechSpaces
import Septic.HasseCechClassInstances

/-! Записка 55. §3. Разложение полного векторного комплекса и его когомологий по постоянному базису. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open scoped Charts
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

noncomputable def component (k : Type) [Field k] (M : Type) [Field M] [Algebra k M] (I : Parts four) :
    Exterior M four →ₗ[k] M :=
  (coefficient (Wedges.labels M) I).restrictScalars k

omit [CharP M 17] in
theorem component_preserves (k : Type) [Field k] [Algebra k M] (t : M) (I : Parts four) :
    (vectors k t four).Respects (scalar k t) (component k M I) :=
  ⟨fun _ h => h I,fun _ h => h I,fun _ h => h I⟩

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

noncomputable def components (k : Type) [Field k] [Algebra k M] (t : M) (four : Bool) :
    (vectors k t four).Coh →ₗ[k] (Parts four → (scalar k t).Coh) :=
  LinearMap.pi fun I => (component_preserves k t I).coh

noncomputable def pack (v : Parts four → M) : Exterior M four :=
  (standardCoordinates M four).symm v

theorem unpack (v : Parts four → M) (I : Parts four) :
    coefficient (Wedges.labels M) I (pack v) = v I :=
  congrFun ((standardCoordinates M four).apply_symm_apply v) I

omit [CharP k 17] in
theorem components_onto :
    Function.Surjective (components k t four) := by
  intro u
  choose v hv using fun I => (scalar k t).onto (u I)
  let y := pack (fun I => (v I).val)
  have hy : y ∈ (vectors k t four).overlap := by
    intro I
    rw [show y = pack _ from rfl,unpack]
    exact (v I).property
  refine ⟨(vectors k t four).classOf ⟨y,hy⟩,?_⟩
  funext I
  refine Eq.trans ?_ (hv I)
  exact congrArg (scalar k t).classOf (Subtype.ext (unpack _ I))

omit [CharP k 17] in
theorem components_inj : Function.Injective (components k t four) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  obtain ⟨y,rfl⟩ := (vectors k t four).onto q
  have he (I : Parts four) :
      ∃ l ∈ (scalar k t).left, ∃ r ∈ (scalar k t).right,
        l + r = coefficient (Wedges.labels M) I y.val :=
    ((scalar k t).zero_iff ((component_preserves k t I).onOverlap y)).mp (congrFun hq I)
  choose l hl r hr h using he
  rw [Charts.zero_iff]
  refine ⟨pack l,fun I => ?_,pack r,fun I => ?_,?_⟩
  · rw [unpack];exact hl I
  · rw [unpack];exact hr I
  apply (standardCoordinates M four).injective
  funext I
  change coefficient (Wedges.labels M) I _ = coefficient (Wedges.labels M) I _
  rw [LinearMap.map_add,unpack,unpack,h]

noncomputable def decompose (k : Type) [Field k] [Algebra k M] (t : M) (four : Bool) :
    (vectors k t four).Coh ≃ₗ[k] (Parts four → (scalar k t).Coh) :=
  LinearEquiv.ofBijective (components k t four) ⟨components_inj,components_onto⟩


end Cech

end Septic.HasseWitt
