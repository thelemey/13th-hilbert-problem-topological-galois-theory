import Septic.QuarticMotionPrincipalPiece

/-! Записка 62. §8. От касательного критерия к начальной части в каждой степени. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}

def ChartSpans (e : A →ₐ[k] k) (R : IntermediateField k M) (h : M) :=
  ∀ D : A →ₗ[k] k, AtPoint e D →
    (∀ x ∈ RingHom.ker e, x ∈ pieces (RingHom.ker e) R h 1 → D x = 0) → ∀ x, D x = 0

theorem ChartSpans.first (ht : ChartSpans e R h) (hx : x ∈ RingHom.ker e) :
    x ∈ pieces (RingHom.ker e) R h 1 := by
  let I := RingHom.ker e
  let J := pieces I R h 1
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p:=J) (x:=x) hn (by infer_instance)
  have hz (y : A) (hy : y ∈ J) : f y = 0 := by
    have hu : f y ∈ (J).map f := Submodule.mem_map_of_mem hy
    rw [he] at hu
    exact hu
  let G := f - f 1 • e.toLinearMap
  have hg (z : A) : G z = f z - f 1 * e z := rfl
  have hd : AtPoint e G := by
    intro a b
    have hu := hz _ (show (a - algebraMap k A (e a)) * (b - algebraMap k A (e b)) ∈ J from
      ⟨0,_,by rw [show (1:ℕ)+1=2 from rfl,pow_two];exact Ideal.mul_mem_mul (center_in_kernel e a) (center_in_kernel e b),by simp⟩)
    simp only [sub_mul,mul_sub,map_sub,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,map_smul,smul_eq_mul] at hu
    rw [hg,hg,hg,map_mul e]
    linear_combination hu
  have hs (y : A) (hy : y ∈ I) (hy' : y ∈ J) : G y = 0 := by
    rw [hg,RingHom.mem_ker.mp hy,mul_zero,sub_zero]
    exact hz y hy'
  exact hf (by simpa only [hg,RingHom.mem_ker.mp hx,mul_zero,sub_zero] using ht G hd hs x)

theorem ChartSpans.all (ht : ChartSpans e R h) (hx : x ∈ RingHom.ker e ^ n) :
    x ∈ pieces (RingHom.ker e) R h n := by
  induction n generalizing x with
  | zero =>
    refine ⟨algebraMap k R (e x),x - algebraMap k A (e x),?_,?_⟩
    · simpa only [zero_add,pow_one] using center_in_kernel e x
    change (x : M) = h^0 * algebraMap k M (e x) + ((x:M) - algebraMap k M (e x))
    rw [pow_zero,one_mul,add_comm,sub_add_cancel]
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun _ _ => add_mem)
    exact piece_mul ha (show b ∈ RingHom.ker e ^ 1 by rw [pow_one];exact hb)
      (ih ha) (ht.first hb)

end Septic.QuarticMotion
