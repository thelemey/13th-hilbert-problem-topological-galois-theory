import Septic.TorusFlips

/-! Записка 57. §2. Координатное кольцо тора и его обратимые координаты в объемлющем поле. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

noncomputable section

def torus (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (Set.range x ∪ Set.range fun i => (x i)⁻¹)

def coord (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) (i : Fin n) : torus k x :=
  ⟨x i,Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))⟩

def recip (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) (i : Fin n) : torus k x :=
  ⟨(x i)⁻¹,Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))⟩

theorem coord_ne (hi : AlgebraicIndependent k x) (i : Fin n) : x i ≠ 0 := by
  intro he
  exact hi.transcendental i (by rw [he];exact isAlgebraic_zero)

theorem coord_mul (hi : AlgebraicIndependent k x) (i : Fin n) :
    coord k x i * recip k x i = 1 := Subtype.ext (mul_inv_cancel₀ (coord_ne hi i))

theorem coord_unit (hi : AlgebraicIndependent k x) (i : Fin n) : IsUnit (coord k x i) :=
  isUnit_iff_exists_inv.mpr ⟨_,coord_mul hi i⟩

theorem torus_gen (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    Algebra.adjoin k (Set.range (coord k x) ∪ Set.range (recip k x)) = ⊤ := by
  let T := torus k x
  let A := Algebra.adjoin k (Set.range (coord k x) ∪ Set.range (recip k x))
  have he : T ≤ A.map T.val := by
    refine Algebra.adjoin_le ?_
    rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨coord k x i,Algebra.subset_adjoin (Or.inl (Set.mem_range_self i)),rfl⟩
    exact ⟨recip k x i,Algebra.subset_adjoin (Or.inr (Set.mem_range_self i)),rfl⟩
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨u,hu,he⟩ := he z.property
  exact (show u = z from Subtype.ext he) ▸ hu

theorem torus_in_field (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    torus k x ≤ (generated k x).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (inside k x i).property
  exact (generated k x).inv_mem (inside k x i).property

def polyToRing (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    MvPolynomial (Fin n) k →ₐ[k] torus k x := aeval (coord k x)

theorem coe_polyToRing (x : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    (polyToRing k x P).val = aeval x P := by
  have he : (torus k x).val.comp (polyToRing k x) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,polyToRing,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun he P

theorem polyToRing_injective (hi : AlgebraicIndependent k x) :
    Function.Injective (polyToRing k x) := by
  intro P Q he
  apply (algebraicIndependent_iff_injective_aeval.mp hi)
  rw [← coe_polyToRing,← coe_polyToRing,he]

end

end Septic.Torus
