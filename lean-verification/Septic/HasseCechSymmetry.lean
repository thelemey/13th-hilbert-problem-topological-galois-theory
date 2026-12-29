import Septic.HasseCechComplex

/-! Записка 55. §3. Действие S₇ на комплексе и факторе. Усредняющий проектор над полем характеристики 17. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

variable {A : Charts k E}

structure Symmetry (A : Charts k E) where
  op : Perm Label → (E →ₗ[k] E)
  preserves : ∀ g, A.Respects A (op g)
  unit : ∀ x, op 1 x = x
  product : ∀ g h x, op (g*h) x = op g (op h x)

namespace Symmetry

variable (R : Symmetry A)

def onCoh (g : Perm Label) := (R.preserves g).coh

theorem on_mk (g : Perm Label) (x : A.overlap) :
    R.onCoh g (A.classOf x) = A.classOf ((R.preserves g).onOverlap x) := rfl

theorem coh_one (x : A.Coh) : R.onCoh 1 x = x := by
  obtain ⟨y,rfl⟩ := A.onto x
  exact congrArg A.classOf (Subtype.ext (R.unit y.val))

theorem coh_mul (g h : Perm Label) (x : A.Coh) :
    R.onCoh (g*h) x = R.onCoh g (R.onCoh h x) := by
  obtain ⟨y,rfl⟩ := A.onto x
  exact congrArg A.classOf (Subtype.ext (R.product g h y.val))

def invariant (x : E) := ∀ g, R.op g x = x

def fixed (x : A.Coh) := ∀ g, R.onCoh g x = x

noncomputable def project : E →ₗ[k] E :=
  (Fintype.card (Perm Label) : k)⁻¹ • ∑ g, R.op g

theorem proj_apply (x : E) :
    R.project x = (Fintype.card (Perm Label) : k)⁻¹ • ∑ g, R.op g x := by
  rw [project,LinearMap.smul_apply,LinearMap.sum_apply]

theorem proj_fixed (x : E) : R.invariant (R.project x) := by
  intro g
  rw [R.proj_apply,map_smul,map_sum]
  simp only [← R.product]
  exact congrArg ((Fintype.card (Perm Label) : k)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => R.op h x))

theorem group_unit (k : Type) [Field k] [CharP k 17] :
    (Fintype.card (Perm Label) : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k 17,Fintype.card_perm,Fintype.card_fin]
  decide

theorem proj_fix [CharP k 17] {x : E} (hx : R.invariant x) : R.project x = x := by
  rw [proj_apply,sum_congr rfl (fun g _ => hx g),sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (group_unit k)]

end Symmetry


end Cech

end Septic.HasseWitt
