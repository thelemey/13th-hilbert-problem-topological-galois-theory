import Septic.DifferentialBasis

/-! Записка 47. Если два дифференцирования совпадают по модулю
произвольного линейного подпространства на базисе трансцендентности,
то они совпадают по тому же модулю на всём поле. -/
namespace Septic
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] [IsScalarTower k M N] {ι : Type}
open IntermediateField

def derivativeDifference (d : Derivation k M M) (δ : Derivation k N N) :
    Derivation k M N where
  toFun x := δ (algebraMap M N x) - algebraMap M N (d x)
  map_add' _ _ := by simp; abel
  map_smul' r x := by
    have he (y : M) : algebraMap M N (r • y) = r • algebraMap M N y :=
      (IsScalarTower.toAlgHom k M N).toLinearMap.map_smul r y
    rw [he,δ.map_smul,d.map_smul,he,smul_sub]
    rfl
  map_one_eq_zero' := by simp
  leibniz' x y := by
    let j := algebraMap M N
    change δ (j (x*y)) - j (d (x*y)) = x • (δ (j y) - j (d y)) + y • (δ (j x) - j (d x))
    rw [map_mul,δ.leibniz,d.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    unfold j
    ring

theorem derivative_difference [CharZero M] {v : ι → M} (hv : IsTranscendenceBasis k v)
    (d : Derivation k M M) (δ : Derivation k N N) (S : Submodule M N)
    (h : ∀ i, δ (algebraMap M N (v i)) - algebraMap M N (d (v i)) ∈ S) (x : M) :
    δ (algebraMap M N x) - algebraMap M N (d x) ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
  intro l hl
  let D := l.compDer (derivativeDifference d δ)
  have he : ∀ y ∈ adjoin k (Set.range v), D y = 0 := by
    apply zero_on_generated
    rintro _ ⟨i,rfl⟩
    exact (Submodule.mem_dualAnnihilator l).mp hl _ (h i)
  letI := hv.isAlgebraic_field
  have hh : D x = 0 := zero_on_algebraic (overConstants D _ he) (Algebra.IsAlgebraic.isAlgebraic x)
  exact hh

end Septic
