import Septic.CongruenceOrbit
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Записка 27, §2. Нормальность и оценка индекса для заданной редукции. -/
namespace Septic.Congruence
variable {G A Q : Type} [Group G] [Ring A] [Group Q]
    (ρ : G →* A) (q : G →* Q)

def star : Subgroup G :=
  Subgroup.closure {g | q g = 1 ∨ IsNilpotent (ρ g-1)}

theorem conjugate_unipotent {x : G} (h : IsNilpotent (ρ x-1)) (a : G) :
    IsNilpotent (ρ (a*x*a⁻¹)-1) := by
  obtain ⟨n,hn⟩ := h
  have he : SemiconjBy (ρ a) (ρ x-1) (ρ (a*x*a⁻¹)-1) := by
    change ρ a * (ρ x-1) = (ρ (a*x*a⁻¹)-1) * ρ a
    rw [mul_sub,sub_mul,mul_one,one_mul,← map_mul,← map_mul,inv_mul_cancel_right]
  refine ⟨n,?_⟩
  have hh := he.pow_right n
  change ρ a * (ρ x-1)^n = (ρ (a*x*a⁻¹)-1)^n * ρ a at hh
  have ht := congrArg (fun z => z * ρ a⁻¹) hh
  simp only [hn,mul_zero,zero_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] at ht
  simpa only [mul_assoc] using ht.symm

theorem normal_star : (star ρ q).Normal := by
  let S := {g | q g = 1 ∨ IsNilpotent (ρ g-1)}
  have he : star ρ q = Subgroup.normalClosure S := by
    change Subgroup.closure S = Subgroup.closure (Group.conjugatesOfSet S)
    apply le_antisymm Subgroup.closure_le_normalClosure
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨x,hx,hg⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨a,rfl⟩ := isConj_iff.mp hg
    apply Subgroup.subset_closure
    change q x = 1 ∨ IsNilpotent (ρ x-1) at hx
    rcases hx with hx|hx
    · left
      rw [map_mul,map_mul,hx,mul_one,map_inv,mul_inv_cancel]
    exact Or.inr (conjugate_unipotent ρ hx a)
  rw [he]
  infer_instance

theorem index_star [Finite Q] : (star ρ q).FiniteIndex ∧ (star ρ q).index ≤ Nat.card Q := by
  have h : q.ker ≤ star ρ q := fun g hg => Subgroup.subset_closure (Or.inl hg)
  have hd := Subgroup.index_dvd_of_le h
  rw [Subgroup.index_ker] at hd
  exact ⟨Subgroup.finiteIndex_of_le h,(Nat.le_of_dvd Nat.card_pos hd).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℤ A]

theorem star_le (j : A →ₐ[ℤ] Module.End ℚ V)
    (hq : ∀ g, q g = 1 → ∃ b, ρ g = 1+3*b) :
    star ρ q ≤ subgroupStar (j.toMonoidHom.comp ρ) := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  apply Subgroup.subset_closure
  change Generator (j (ρ g))
  rcases hg with h|h
  · obtain ⟨b,hb⟩ := hq g h
    exact Or.inr ⟨j b,IsIntegral.map j (IsIntegral.of_finite ℤ b),by
      rw [hb,map_add,map_one,map_mul,map_ofNat]⟩
  apply Or.inl
  rw [← map_one j,← map_sub]
  exact h.map j

end Septic.Congruence

/-! Записка 27, §2. Матрицы целочисленной монодромии в базисе решётки. -/
namespace Septic.Congruence
open Matrix
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    (T : G →* GeneralLinearGroup ι ℤ)

def integralAction : G →* Matrix ι ι ℤ := (Units.coeHom _).comp T

def modThree : G →* GeneralLinearGroup ι (ZMod 3) :=
  (GeneralLinearGroup.map (Int.castRingHom (ZMod 3))).comp T

theorem kernel_lift (g : G) (hg : modThree T g = 1) :
    ∃ B, integralAction T g = 1+3*B := by
  let f := (Int.castRingHom (ZMod 3)).mapMatrix (m := ι)
  have he : f (integralAction T g - 1) = 0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact congrArg Units.val hg
  have hd : ∀ i j, (3 : ℤ) ∣ (integralAction T g - 1) i j := by
    intro i j
    have hh := congrArg (fun M : Matrix ι ι (ZMod 3) => M i j) he
    simpa only [Nat.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((integralAction T g-1) i j) 3).mp hh
  choose b hb using hd
  refine ⟨Matrix.of b,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add,show (3: Matrix ι ι ℤ) * Matrix.of b = 3 • Matrix.of b by rw [nsmul_eq_mul,Nat.cast_ofNat]]
  ext i j
  rw [Matrix.smul_apply,Matrix.of_apply,nsmul_eq_mul,Nat.cast_ofNat]
  exact hb i j

def latticeStar : Subgroup G := star (integralAction T) (modThree T)

theorem lattice_bound : (latticeStar T).Normal ∧ (latticeStar T).FiniteIndex ∧
    (latticeStar T).index ≤ Nat.card (GeneralLinearGroup ι (ZMod 3)) :=
  ⟨normal_star _ _,index_star _ _⟩

end Septic.Congruence

/-! Записка 27. Лемма 3 для комплексных векторов и подпространств. -/
namespace Septic.Congruence
open Matrix
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    (T : G →* GeneralLinearGroup ι ℤ)

noncomputable def forgetComplex :
    Module.End ℂ (ι → ℂ) →+* Module.End ℚ (ι → ℂ) where
  toFun f := f.restrictScalars ℚ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def complexify : Matrix ι ι ℤ →ₐ[ℤ] Module.End ℚ (ι → ℂ) :=
  RingHom.toIntAlgHom (forgetComplex.comp
    (Matrix.toLinAlgEquiv'.toRingHom.comp (Int.castRingHom ℂ).mapMatrix))

noncomputable def onComplex : G →* Module.End ℚ (ι → ℂ) :=
  complexify.toMonoidHom.comp (integralAction T)

theorem complex_apply (g : G) (v : ι → ℂ) :
    onComplex T g v = ((T g).val.map (Int.castRingHom ℂ)).mulVec v := rfl

theorem finite_vector {v : ι → ℂ} (hv : (Set.range fun g => onComplex T g v).Finite)
    {g : G} (hg : g ∈ latticeStar T) : onComplex T g v = v :=
  fixes (onComplex T) hv (star_le (integralAction T) (modThree T) (complexify (ι := ι)) (kernel_lift T) hg)

theorem finite_space (W : Submodule ℂ (ι → ℂ))
    (hw : (Set.range fun g => onComplex T g '' (W : Set (ι → ℂ))).Finite)
    {g : G} (hg : g ∈ latticeStar T) :
    onComplex T g '' (W : Set (ι → ℂ)) = (W : Set (ι → ℂ)) :=
  stabilizes_space (onComplex T) (W.restrictScalars ℚ) hw
    (star_le (integralAction T) (modThree T) (complexify (ι := ι)) (kernel_lift T) hg)

end Septic.Congruence
