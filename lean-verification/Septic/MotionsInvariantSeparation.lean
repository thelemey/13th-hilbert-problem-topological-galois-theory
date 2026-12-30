import Septic.MotionsInvariantScaling

/-! Записка 61. §6. Полная система кратной степени свободна от базисных точек и разделяет орбиты. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}

theorem FullSystem.extend (h : FullSystem G i D T) {c : M}
    (he : ∀ q : T, orbitValues T y q = c * orbitValues T x q)
    (hf : OrbitFixed G i P) (hd : P.IsHomogeneous D) : aeval y P = c * aeval x P := by
  have hp : P ∈ Submodule.span k (↑T : Set (MvPolynomial (Fin n) k)) := h.2 ⟨hf,hd⟩
  clear hf hd
  induction hp using Submodule.span_induction with
  | mem p hp => exact he ⟨p,hp⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add,map_add,hp,hq,mul_add]
  | smul a p _ hp => rw [map_smul,map_smul,hp,mul_smul_comm]

theorem FullSystem.base_free [Infinite k] (h : FullSystem G i (Fintype.card G * e) T)
    (hx : Varies x) : ∃ q : T, orbitValues T x q ≠ 0 := by
  obtain ⟨S,hs⟩ := orbit_coordinates k G i
  obtain ⟨p,hp⟩ := hs.base_free hx
  by_contra! hz
  have hu := h.extend (x:=x) (y:=x) (c:=0) (fun q => (hz q).trans (zero_mul _).symm)
    ((hs.fixed p).pow e) ((hs.homogeneous p.property).pow e)
  rw [zero_mul,map_pow] at hu
  exact pow_ne_zero e hp hu

theorem FullSystem.separate [Infinite k] [Infinite M]
    (h : FullSystem G i (Fintype.card G * e) T) (he : 0 < e)
    (hx : Varies x) (hy : Varies y) :
    (∃ c : M, c ≠ 0 ∧ ∀ p : T, orbitValues T y p = c * orbitValues T x p) ↔
      SameOrbit G x y := by
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨S,hs⟩ := orbit_coordinates k G i
    obtain ⟨p,hp⟩ := hs.base_free hx
    apply (hs.separate hx hy).mp
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hm := h.extend hu ((hs.fixed p).pow (r+1)) ((hs.homogeneous p.property).pow (r+1))
    rw [map_pow,map_pow] at hm
    have hn : orbitValues S y p ≠ 0 := by
      intro hz
      exact mul_ne_zero hc (pow_ne_zero _ hp) (hm.symm.trans (by
        change orbitValues S y p ^ (r+1) = 0
        rw [hz,zero_pow (by omega)]))
    refine ⟨(c * orbitValues S x p ^ r) / orbitValues S y p ^ r,
      div_ne_zero (mul_ne_zero hc (pow_ne_zero _ hp)) (pow_ne_zero _ hn),fun q => ?_⟩
    have ht := h.extend hu (((hs.fixed p).pow r).mul (hs.fixed q))
      (by rw [Nat.mul_succ]; exact ((hs.homogeneous p.property).pow r).mul (hs.homogeneous q.property))
    simp only [map_mul,map_pow] at ht
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hn),mul_comm,mul_assoc]
    exact ht
  rintro ⟨g,a,b,ha,hg⟩
  refine ⟨a ^ (Fintype.card G * e),pow_ne_zero _ ha,fun p => ?_⟩
  rw [← h.invariant y g,show y ∘ g.val = fun l => a*x l+b from funext hg,h.affine]

end Septic.Motions
