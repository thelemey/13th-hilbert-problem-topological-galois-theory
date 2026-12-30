import Septic.TorusEtale

/-! Записка 57. §2. Разные точки над единицей с совпадающими суммами на нормализации. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

variable [CharZero k] [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

theorem collision (hn : 2 ≤ n) :
    ∃ f g : torus k y →ₐ[k] k, f ≠ g ∧ f.comp (squares k hy) = g.comp (squares k hy) ∧
      (∀ i, f (squares k hy (coord k x i)) = 1) ∧
      f (∑ i, coord k y i) = g (∑ i, coord k y i) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hn' : i ≠ j := by simp [i,j]
  let t (a l : Fin n) : k := if l = a then -1 else 1
  have hu (a l : Fin n) : IsUnit (t a l) := by unfold t;split <;> simp
  have ht (a l : Fin n) : t a l ^ 2 = 1 := by unfold t;split <;> simp
  have hs (a : Fin n) : (∑ l, t a l) = (n:k)-2 := by
    have hh (l) : t a l = 1 - if l = a then (2:k) else 0 := by
      unfold t
      split <;> norm_num
    simp [hh,sum_sub_distrib]
  obtain ⟨f,hf,_⟩ := evaluate_units (radical_independent hi hy) _ (hu i)
  obtain ⟨g,hg,_⟩ := evaluate_units (radical_independent hi hy) _ (hu j)
  refine ⟨f,g,?_,?_,?_,?_⟩
  · intro he
    have hh := hf i
    rw [he,hg] at hh
    simp [t,hn',show (1:k) ≠ -1 by norm_num] at hh
  · apply ring_ext hi
    intro l
    rw [AlgHom.comp_apply,AlgHom.comp_apply,squares_coord hy,map_pow,map_pow,hf,hg,ht,ht]
  · intro l
    rw [squares_coord hy,map_pow,hf,ht]
  simp only [map_sum,hf,hg,hs]

end Septic.Torus
