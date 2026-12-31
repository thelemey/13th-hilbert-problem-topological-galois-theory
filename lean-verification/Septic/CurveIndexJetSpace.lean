import Septic.CurveIndexJetSystem
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Записка 04. §7, лемма 4. Конечномерность полного пространства инвариантных уравнений. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}

noncomputable def jetSpace (π : G →* Equiv.Perm J) (R : G →* Matrix I I k) (m : ℕ) :
    Submodule k (I → MvPolynomial J k) where
  carrier := {f | JetSystem π R m f}
  zero_mem' := by
    refine ⟨?_,fun _ => isHomogeneous_zero _ _ _⟩
    intro g i
    simp
  add_mem' := by
    intro p q hp hq
    refine ⟨?_,fun i => (hp.2 i).add (hq.2 i)⟩
    intro g i
    simp only [Pi.add_apply,map_add,hp.1 g i,hq.1 g i,add_mul,sum_add_distrib]
  smul_mem' := by
    intro c p hp
    refine ⟨?_,fun i => ?_⟩
    · intro g i
      simp only [Pi.smul_apply,map_smul,hp.1 g i,Finset.smul_sum,smul_mul_assoc]
    rw [Pi.smul_apply,← C_mul']
    exact (hp.2 i).C_mul c

theorem finite_jet_space (π : G →* Equiv.Perm J) (R : G →* Matrix I I k) (m : ℕ) :
    FiniteDimensional k (jetSpace π R m) := by
  let T := restrictTotalDegree J k (jetDegree G m)
  let f : jetSpace π R m →ₗ[k] (I → T) := {
    toFun p i := ⟨p.val i,(mem_restrictTotalDegree _ _ _).mpr (p.property.2 i).totalDegree_le⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective f (fun p q h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

end Septic.CurveIndex
