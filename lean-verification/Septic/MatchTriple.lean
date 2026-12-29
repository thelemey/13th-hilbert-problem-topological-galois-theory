import Septic.QuarterFrame
import Septic.DiagramPencil

/-! Записка 50. Лемма 2. Совмещение любой тройки меток одной дробно-линейной заменой. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

def Matches (f : Frame M) (x y : M) : Prop := (f.c*x+f.e)*y = f.a*x+f.b

theorem Matches.finite {f : Frame M} {x y : M} (h : Matches f x y) : f.c*x+f.e ≠ 0 := by
  intro hn
  apply f.det
  unfold Matches at h
  linear_combination f.c*h + (f.a-f.c*y)*hn

noncomputable def matched (f : Frame M) (t u : Label → M) : Finset Label :=
  univ.filter (fun i => Matches f (t i) (u i))

theorem mem_matched {f : Frame M} : i ∈ matched f t u ↔ Matches f (t i) (u i) := by
  simp [matched]

def NoSix (t u : Label → M) : Prop := ∀ f : Frame M, (matched f t u).card ≤ 5

theorem match_three (ht : Function.Injective t) (hu : Function.Injective u)
    (hs : s.card = 3) : ∃ f : Frame M, s ⊆ matched f t u := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  let A := (t j-t k)*(u j-u i)
  let B := (t j-t i)*(u j-u k)
  have ha : A ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (ht.ne hjk)) (sub_ne_zero.mpr (hu.ne hij.symm))
  have hb : B ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (ht.ne hij.symm)) (sub_ne_zero.mpr (hu.ne hjk))
  let f : Frame M := ⟨A*u k-B*u i,-A*t i*u k+B*t k*u i,A-B,-A*t i+B*t k,by
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr (ht.ne hik.symm)))
      (sub_ne_zero.mpr (hu.ne hik.symm)) using 1
    ring⟩
  refine ⟨f,?_⟩
  intro l hl
  rw [mem_matched]
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl <;> simp only [Matches,f,A,B] <;> ring

end Septic.Descent
