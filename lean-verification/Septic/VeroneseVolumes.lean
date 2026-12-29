import Septic.MatchTriple

/-! Записка 50. Лемма 2. Определители троек на конике и явная дробно-линейная замена. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

def volume (X : Form M) (x y z : M) : M :=
  determinant ![fun j => quad (X j) x,fun j => quad (X j) y,fun j => quad (X j) z]

set_option maxHeartbeats 850000 in
theorem volume_eq (X : Form M) (x y z : M) :
    volume X x y z = determinant X * (y-x)*(z-x)*(z-y) := by
  simp [volume,determinant,normal,quad]
  ring

theorem volume_scale {X Y : Form M} {x y z a b c r s t : M}
    (hx : ∀ j, quad (X j) x = a*quad (Y j) r) (hy : ∀ j, quad (X j) y = b*quad (Y j) s)
    (hz : ∀ j, quad (X j) z = c*quad (Y j) t) :
    volume X x y z = a*b*c*volume Y r s t := by
  simp [volume,determinant,normal,hx,hy,hz]
  ring

theorem weighted_graph (ht : Function.Injective t) (hu : Function.Injective u)
    {r : Finset Label} (hr : 1 < r.card) {d : Label → M} (hd : ∀ i ∈ r, d i ≠ 0)
    {k : M}
    (he : ∀ i ∈ r, ∀ j ∈ r, k*(t j-t i) = d i*d j*(u j-u i)) :
    ∃ f : Frame M, r ⊆ matched f t u := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hr
  let f : Frame M := ⟨d i*u i-d j*u j, -d i*u i*t j+d j*u j*t i,
    d i-d j,-d i*t j+d j*t i,by
      convert mul_ne_zero (mul_ne_zero (mul_ne_zero (hd i hi) (hd j hj))
        (sub_ne_zero.mpr (ht.ne hij))) (sub_ne_zero.mpr (hu.ne hij)) using 1
      ring⟩
  refine ⟨f,?_⟩
  intro l hl
  rw [mem_matched,Matches]
  apply mul_left_cancel₀ (hd l hl)
  simp only [f]
  linear_combination -(t l-t j)*he i hi l hl + (t l-t i)*he j hj l hl

end Septic.Descent
