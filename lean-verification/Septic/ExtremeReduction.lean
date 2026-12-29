import Septic.ExtremePoles

/-! Записка 51. Получение трёх обычных меток из ненулевой редукции корней. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

theorem extreme [CharZero M] [CharZero (Resid v.valuationSubring)]
    (hx : Hamilton x) (hp : ∏ i, x i = -1) (e : Label) :
    ∃ n i j l, Extreme v x e n i j l := by
  obtain ⟨hn,_,a,ha⟩ := balanced v hp
  obtain ⟨c,u,hc,hu,hh,hi⟩ := hx.integral v.valuationSubring ⟨a,hn a⟩
  let n := placeOrder v c
  have hn' : 0 ≤ n := by
    have hg := order_nonneg _ (hu a).val_le
    rw [order_mul v hc (hn a)] at hg
    unfold n
    omega
  have hpol (i) (hi : u i ≠ 0) : (poleOrder v (x i) : ℤ) = n := by
    have he := (hu i).order_zero hi
    rw [order_mul v hc (hn i)] at he
    unfold n at *
    unfold poleOrder
    omega
  have hpair (i j) (hi : u i ≠ 0) (hj : u j ≠ 0) (hij : u i ≠ u j) :
      contact v x i j = n := by
    have hh := (hu i).sub (hu j)
    rw [← mul_sub] at hh
    have hne := sub_ne_zero.mpr hij
    have he := hh.order_zero hne
    rw [order_mul v hc (right_ne_zero_of_mul (hh.ne_zero hne))] at he
    rw [contact,diagonalOrder,hpol i hi,hpol j hj]
    unfold n
    omega
  obtain ⟨i,j,l,r,hie,hje,hle,hi,hj,hl,hr,hij,hil,hjl,hir,hjr,hlr⟩ := four_away hh hi e
  have hab {i j} (h : u i ≠ u j) : i ≠ j := mt (congrArg u) h
  exact ⟨n,i,j,l,hn',four_mass (hab hij) (hab hil) (hab hir) (hab hjl) (hab hjr) (hab hlr)
    (hpol _ hi) (hpol _ hj) (hpol _ hl) (hpol _ hr),hie,hje,hle,hab hij,hab hil,hab hjl,
    hpol _ hi,hpair _ _ hi hj hij,hpair _ _ hi hl hil,hpair _ _ hj hl hjl⟩

end Septic.Parameters
