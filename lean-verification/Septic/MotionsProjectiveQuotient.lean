import Septic.MotionsInvariantImage
import Septic.MotionsVeronesePresentation

/-! Записка 61. §6. Однородная модель фактора, её геометрические точки и слои. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}

variable {B : Finset (MvPolynomial T k)}

structure QuotientModel (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (e : ℕ)
    (T : Finset (MvPolynomial (Fin n) k)) (B : Finset (MvPolynomial T k)) : Prop where
  pos : 0 < e
  system : FullSystem G i (Fintype.card G * e) T
  ring : GeneratesVeronese G i (Fintype.card G * e) T
  equations : OrbitEquations T B

theorem projective_quotient (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    ∃ (e : ℕ) (T : Finset (MvPolynomial (Fin n) k)) (B : Finset (MvPolynomial T k)),
      QuotientModel G i e T B := by
  obtain ⟨S,hs⟩ := orbit_coordinates k G i
  obtain ⟨e,he,T,ht,hv⟩ := hs.veronese
  obtain ⟨B,hb⟩ := ht.equations (Nat.mul_pos Fintype.card_pos he)
  exact ⟨e,T,B,he,ht,hv,hb⟩

theorem QuotientModel.graded (h : QuotientModel G i e T B) :
    P ∈ invForms k G i (Fintype.card G * e * r) ↔
      ∃ Q : MvPolynomial T k, Q.IsHomogeneous r ∧ aeval (fun t : T => t.val) Q = P := by
  constructor
  · intro hp
    exact h.ring.present h.system (Nat.mul_pos Fintype.card_pos h.pos) hp.1 hp.2
  rintro ⟨Q,hQ,rfl⟩
  exact h.system.substitute hQ

theorem QuotientModel.varies [Infinite k] (h : QuotientModel G i e T B) :
    Varies x ↔ orbitValues T x ≠ 0 := by
  constructor
  · intro hx hz
    obtain ⟨p,hp⟩ := h.system.base_free hx
    exact hp (congrFun hz p)
  intro hx
  by_contra hn
  apply hx
  have he : x = fun l => 0*x l+x i := by
    funext l
    rw [zero_mul,zero_add]
    exact by_contra fun hl => hn ⟨i,l,hl⟩
  funext p
  conv_lhs =>
    rw [he,h.system.affine,zero_pow (Nat.mul_pos Fintype.card_pos h.pos).ne',zero_mul]
  rfl

theorem QuotientModel.points [IsAlgClosed M] [Infinite k] (h : QuotientModel G i e T B)
    (u : T → M) :
    (u ≠ 0 ∧ ∀ Q ∈ B, aeval u Q = 0) ↔
      ∃ x : Fin n → M, Varies x ∧ orbitValues T x = u := by
  rw [h.system.geometric h.pos h.equations]
  constructor
  · rintro ⟨hu,x,_,rfl⟩
    exact ⟨x,h.varies.mpr hu,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨h.varies.mp hx,(h.system.geometric h.pos h.equations _).mp (h.equations.vanish x)⟩

theorem QuotientModel.fiber [Infinite k] [Infinite M] (h : QuotientModel G i e T B)
    (hx : Varies x) (hy : Varies y) :
    (∃ c : M, c ≠ 0 ∧ ∀ p : T, orbitValues T y p = c * orbitValues T x p) ↔
      SameOrbit G x y :=
  h.system.separate h.pos hx hy

end Septic.Motions
