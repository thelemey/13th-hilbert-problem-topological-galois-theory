import Septic.TwoExternal
import Septic.CrossRank

/-! Записка 44, §§4–5. Если двойные отношения ранга три алгебраичны
над двумя параметрами и полем ранга не выше одного, то оба параметра
независимы над этим полем. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k M : Type} [Field F] [Field k] [Field M]

theorem rank_simple [Algebra F M] (p : M) : Algebra.trdeg F F⟮p⟯ ≤ 1 := by
  have hh := trdeg_generators F ![p]
  have hr : Set.range ![p] = {p} := by ext z; simp [eq_comm]
  rw [hr] at hh
  simpa using hh

theorem rank_simple_zero [Algebra F M] {p : M} (hp : IsAlgebraic F p) :
    Algebra.trdeg F F⟮p⟯ = 0 := by
  letI := adjoin.finiteDimensional hp.isIntegral
  exact trdeg_eq_zero

variable [Algebra k M] {x : Label → M} {D : IntermediateField k M}

theorem rank_bound [Algebra F M] [Algebra k F] [IsScalarTower k F M]
    (S : IntermediateField F M) (h : ∀ i, normalized x i ∈ S) :
    crossRank k x ≤ Algebra.trdeg k F + Algebra.trdeg F S := by
  letI : FaithfulSMul F S :=
    (faithfulSMul_iff_algebraMap_injective F S).mpr (algebraMap F S).injective
  have hl : crossField k x ≤ S.restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [trdeg_add_eq k F]
  exact trdeg_le_of_injective (inclusion hl) (inclusion hl).injective

theorem rank_algebraic_bound [Algebra F M] [Algebra k F] [IsScalarTower k F M]
    (S : IntermediateField F M) (h : ∀ i, IsAlgebraic S (normalized x i)) :
    crossRank k x ≤ Algebra.trdeg k F + Algebra.trdeg F S := by
  letI : FaithfulSMul F S :=
    (faithfulSMul_iff_algebraMap_injective F S).mpr (algebraMap F S).injective
  letI : IsScalarTower k S M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hh := rank_bound (k := k) (x := x) (algebraicClosure S M)
    (fun i => mem_algebraicClosure_iff.mpr (h i))
  rwa [trdeg_eq_zero (R := S),add_zero,← trdeg_add_eq k F] at hh

theorem rank_parameters {p q : M} (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x)
    (h : ∀ i, IsAlgebraic D⟮p⟯⟮q⟯ (normalized x i)) :
    Transcendental D p ∧ Transcendental D⟮p⟯ q := by
  let T := D⟮p⟯⟮q⟯
  letI : IsScalarTower k D⟮p⟯ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hl := hx.trans (rank_algebraic_bound T h)
  letI : FaithfulSMul D D⟮p⟯ :=
    (faithfulSMul_iff_algebraMap_injective D D⟮p⟯).mpr (algebraMap D D⟮p⟯).injective
  rw [← trdeg_add_eq k D] at hl
  have ht := hl.trans (add_le_add (add_le_add hd (rank_simple (F := D) p))
    (le_refl _))
  constructor
  · intro hp
    rw [rank_simple_zero hp,add_zero] at hl
    have hu := hl.trans (add_le_add hd (rank_simple (F := D⟮p⟯) q))
    norm_num at hu
  · intro hq
    unfold T at ht
    rw [rank_simple_zero hq] at ht
    norm_num at ht

end Septic
