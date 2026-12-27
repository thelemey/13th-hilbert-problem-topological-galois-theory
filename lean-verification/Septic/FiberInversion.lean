import Septic.ReciprocalChart

/-! Записка 45. Преобразование семёрки и масштаба при инверсии.
После деления на z корни изменяются одним общим множителем. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {l z a b : M}

def invRoots (l z q : M) (y : Label → M) (i : Label) := (-(q-l)/z)*y i
def invScale (l z p q s : M) := s*((p-l)*(q-l))/z^2

theorem inv_roots_projective (hq : q-l ≠ 0) (hz : z ≠ 0) :
    ProjectivePair y (invRoots l z q y) :=
  ⟨-(q-l)/z,0,0,1,by simpa using div_ne_zero (neg_ne_zero.mpr hq) hz,
    fun i => by simp [invRoots]⟩

theorem inv_vector (ht : ∀ i, t i-l ≠ 0) (hq : q-l ≠ 0) (hz : z ≠ 0) (i : Label) :
    fiberVector (invRoots l z q y) (recipAt l ∘ t) (recipAt l q) i =
      fiberVector y t q i / ((t i-l)*z) := by
  simp only [fiberVector,Function.comp_apply,invRoots,recip_sub (ht i) hq]
  field_simp [ht i]

theorem BranchFiber.inversion (h : BranchFiber y t p q s)
    (ht : ∀ i, t i-l ≠ 0) (hp : p-l ≠ 0) (hq : q-l ≠ 0) (hz : z ≠ 0) :
    BranchFiber (invRoots l z q y) (recipAt l ∘ t) (recipAt l p) (recipAt l q)
      (invScale l z p q s) := by
  refine ⟨(recip_projective ht).injective h.inj,
    sub_ne_zero.mp (recip_sep hp hq (sub_ne_zero.mpr h.distinct)),
    div_ne_zero (mul_ne_zero h.scale (mul_ne_zero hp hq)) (pow_ne_zero 2 hz),
    fun i => recip_sep (ht i) hp (h.left i),fun i => recip_sep (ht i) hq (h.right i),fun i => ?_⟩
  simp only [moving,Function.comp_apply,invRoots,invScale,mul_pow,h.square,
    recip_sub (ht i) hp,recip_sub (ht i) hq]
  field_simp [ht i,h.right i]

theorem BranchFiber.normalizer (h : BranchFiber y t p q s) (v : Valuation M ℤᵐ⁰) :
    ∃ z, z ≠ 0 ∧ placeOrder v z = commonOrder v (fiberVector y t q) := by
  obtain ⟨i,_,he⟩ := exists_mem_eq_inf' univ_nonempty
    (fun i => placeOrder v (fiberVector y t q i))
  exact ⟨_,mul_ne_zero (h.nonzero i) (h.right i),he.symm⟩

end Septic
