import Septic.NinetySpectrum

/-! Записка 52. Перестановочные матрицы и перенос спектра сопряжением. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]
open Equiv Equiv.Perm
variable {p q : Perm Label} {t : k} {j : Label → ℕ}

noncomputable def permRep (k : Type) [Field k] : Perm Label →* Matrix Label Label k where
  toFun p := of fun i j => if i = p j then 1 else 0
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' := by
    intro p q
    ext i j
    simp [Matrix.mul_apply]

theorem mul_permRep (C : Matrix Label Label k) (p : Perm Label) (i j : Label) :
    (C * permRep k p) i j = C i (p j) := by
  simp [Matrix.mul_apply,permRep]

theorem permRep_det (p : Perm Label) : (permRep k p).det ≠ 0 := by
  have hh : (permRep k p).det * (permRep k p⁻¹).det = 1 := by
    rw [← det_mul,← map_mul,mul_inv_cancel,map_one,det_one]
  exact left_ne_zero_of_mul_eq_one hh

theorem SpectrumAt.conjugate (h : SpectrumAt (permRep k p) t j) (he : IsConj p q) :
    SpectrumAt (permRep k q) t j := by
  obtain ⟨C,hc,hC⟩ := h
  obtain ⟨σ,rfl⟩ := isConj_iff.mp he
  refine ⟨C * permRep k σ⁻¹,by rw [det_mul]; exact mul_ne_zero hc (permRep_det σ⁻¹),?_⟩
  intro i r
  simpa only [mul_permRep,Perm.mul_apply,Perm.inv_apply_self] using hC i (σ⁻¹ r)

theorem SpectrumAt.square (h : SpectrumAt (permRep k p) t j) :
    SpectrumAt (permRep k (p^2)) (t^2) j := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨C,hc,?_⟩
  intro i r
  simp only [mul_permRep] at hC
  rw [mul_permRep,pow_two,Perm.mul_apply,hC,hC,← mul_assoc,← pow_two,← pow_mul,
    Nat.mul_comm,pow_mul]

end Septic.Ninety
