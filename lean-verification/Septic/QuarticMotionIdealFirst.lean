import Septic.QuarticMotionIdealRatio

/-! Записка 62. §8. Целость делённых приращений проверяется на образующих. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}
variable {V : ValuationSubring M} {σ : R →+* Resid V}

variable {s : Set M} {f : Algebra.adjoin k s →ₐ[k] k}

theorem first_quotient (hb : ∀ a : Algebra.adjoin k s, (a : M) ∈ V)
    (hs : ∀ a : Algebra.adjoin k s, (a : M) ∈ s →
      ((a : M) - algebraMap k M (f a)) / h ∈ V) :
    ∀ a ∈ RingHom.ker f, (a : M) / h ∈ V := by
  let B := Algebra.adjoin k s
  have he (a : B) : ((a : M) - algebraMap k M (f a)) / h ∈ V := by
    obtain ⟨a,ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hs _ ha
    | algebraMap a =>
      change (algebraMap k M a - algebraMap k M (f (algebraMap k B a))) / h ∈ V
      rw [f.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self,zero_div]
      exact zero_mem _
    | add a b ha hb' ih jh =>
      change (a+b - algebraMap k M (f (⟨a,ha⟩ + ⟨b,hb'⟩))) / h ∈ V
      rw [map_add,map_add,add_sub_add_comm,add_div]
      exact add_mem ih jh
    | mul a b ha hb' ih jh =>
      let u : B := ⟨a,ha⟩
      let v : B := ⟨b,hb'⟩
      change (a*b - algebraMap k M (f (u * v))) / h ∈ V
      rw [map_mul,map_mul]
      have hp : algebraMap k M (f u) ∈ V := hb (algebraMap k B (f u))
      have ht : (a*b - algebraMap k M (f u) * algebraMap k M (f v)) / h =
          ((a-algebraMap k M (f u))/h)*b + algebraMap k M (f u)*((b-algebraMap k M (f v))/h) := by
        simp only [div_eq_mul_inv]
        ring
      rw [ht]
      exact add_mem (mul_mem ih (hb v)) (mul_mem hp jh)
  intro x hx
  simpa only [RingHom.mem_ker.mp hx,map_zero,sub_zero] using he x

end Septic.QuarticMotion
