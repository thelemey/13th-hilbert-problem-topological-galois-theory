import Septic.TorusWalsh
import Mathlib.GroupTheory.Perm.Sign

/-! Записка 57. §2. Разбиение корней на блоки по 2ᵈ. Сдвиги и диагональные координаты. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {d m t : ℕ}

open Equiv

abbrev Layout (m d t : ℕ) := (Fin m × Bits d) ⊕ Fin t

def blocks (e : Fin n ≃ Layout m d t) (x : Fin n → Ω) (j : Fin m) (b : Bits d) :=
  x (e.symm (.inl (j,b)))

noncomputable def axes (e : Fin n ≃ Layout m d t) (x : Fin n → Ω) (i : Fin n) : Ω :=
  match e i with
  | .inl (j,a) => walsh (blocks e x j) a
  | .inr _ => x i

def translate (e : Fin n ≃ Layout m d t) (b : Fin m → Bits d) : Perm (Fin n) :=
  (e.trans (sumCongr (prodCongrRight (fun j => Equiv.addRight (b j)))
    (Equiv.refl (Fin t)))).trans e.symm

variable (e : Fin n ≃ Layout m d t)

theorem axes_block (x : Fin n → Ω) (j : Fin m) (a : Bits d) :
    axes e x (e.symm (.inl (j,a))) = walsh (blocks e x j) a := by
  simp [axes]

theorem axes_tail (x : Fin n → Ω) (i : Fin t) :
    axes e x (e.symm (.inr i)) = x (e.symm (.inr i)) := by
  simp [axes]

theorem axes_generate [CharZero Ω] (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    generated k (axes e x) = generated k x := by
  apply le_antisymm <;> apply adjoin_le_iff.mpr <;> rintro _ ⟨i,rfl⟩ <;>
    obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
  · rw [axes_block]
    exact walsh_mem (fun b => (inside k x (e.symm (.inl (j,b)))).property) a
  · rw [axes_tail]
    exact (inside k x _).property
  · have hh (b) := (inside k (axes e x) (e.symm (.inl (j,b)))).property
    simp only [inside,axes_block] at hh
    exact walsh_back (x:=blocks e x j) hh a
  rw [← axes_tail e x l]
  exact (inside k (axes e x) _).property

theorem translate_block (b : Fin m → Bits d) (j : Fin m) (a : Bits d) :
    translate e b (e.symm (.inl (j,a))) = e.symm (.inl (j,a+b j)) := by
  simp [translate]

theorem translate_tail (b : Fin m → Bits d) (i : Fin t) :
    translate e b (e.symm (.inr i)) = e.symm (.inr i) := by
  simp [translate]

theorem translate_sign (b : Fin m → Bits d) :
    (translate e b).sign = ∏ j, Perm.sign (Equiv.addRight (b j)) := by
  rw [translate,Perm.sign_trans_trans_symm,Perm.sign_sumCongr,Perm.sign_prodCongrRight,
    Perm.sign_refl,mul_one]

end Septic.Torus
