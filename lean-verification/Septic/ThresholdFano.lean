import Septic.ThresholdMarks

/-! Записка 53. Разметки плоскости Фано как орбита операции сложения двоичных векторов. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
namespace Fano

@[ext] structure Table where
  val : Label → Label → Label

instance : MulAction (Perm Label) Table where
  smul g t := ⟨fun i j => g (t.val (g.symm i) (g.symm j))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def base : Table :=
  ⟨fun i j => if i = j then i else Fin.ofNat 7 (((i.val+1) ^^^ (j.val+1)) - 1)⟩

abbrev Planes := ↥(orbit (Perm Label) base)
abbrev H := stabilizer (Perm Label) base
abbrev K := stabilizer H (0 : Label)
abbrev L := stabilizer K (1 : Label)

instance finitePlanes : Finite Planes := Finite.finite_mulAction_orbit base
noncomputable instance planeFintype : Fintype Planes := Fintype.ofFinite _
instance planeNonempty : Nonempty Planes := ⟨⟨base,mem_orbit_self _⟩⟩

def plane (a : Perm Label) : Planes := ⟨a • base,mem_orbit _ _⟩

def perm (f r : Label → Label)
    (h : ∀ i, r (f i) = i ∧ f (r i) = i) : Perm Label :=
  ⟨f,r,fun i => (h i).1,fun i => (h i).2⟩

theorem mem_H {a : Perm Label}
    (h : ∀ i j, a (base.val i j) = base.val (a i) (a j)) : a ∈ H := by
  apply mem_stabilizer_iff.mpr
  apply Table.ext
  funext i j
  change a (base.val (a.symm i) (a.symm j)) = _
  rw [h,a.apply_symm_apply,a.apply_symm_apply]

theorem orbit_bound {G X : Type} [Group G] [Finite G] [MulAction G X] (x : X)
    {n : ℕ} (a : Fin n → G) (ha : Function.Injective fun i => a i • x) :
    n * Nat.card (stabilizer G x) ≤ Nat.card G := by
  haveI : Finite (orbit G x) := Finite.finite_mulAction_orbit x
  let f : Fin n → orbit G x := fun i => ⟨a i • x,mem_orbit _ _⟩
  have he := Nat.card_le_card_of_injective f (fun _ _ h => ha (congrArg Subtype.val h))
  rw [Nat.card_fin] at he
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G x),Nat.card_prod]
  exact Nat.mul_le_mul_right _ he

end Fano

end Septic.Threshold
