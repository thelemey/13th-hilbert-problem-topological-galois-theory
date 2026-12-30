import Septic.CurveIndexLocalObstruction
import Septic.CurveIndexValueFlip
import Septic.CurveIndexValueRelations
import Septic.CurveIndexSquareVanish

/-! Записка 04. §6. Исключение последней строки по слою над ветвлением порядка шесть. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
variable [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

theorem no_356 [IsGalois F D] {u v : Point k D}
    (h : CurveField k D) (hi : Function.Injective τ)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
    (hg : gapGenus k D = 379)
    (hw : Nat.card (inertia F w) = 3) (hu : Nat.card (inertia F u) = 5)
    (hv : Nat.card (inertia F v) = 6) : False := by
  obtain ⟨s,hs⟩ := generator (D:=F) (w:=w) h
  obtain ⟨t,ht⟩ := generator (D:=F) (w:=v) h
  rw [hw] at hs
  rw [hv] at ht
  obtain ⟨hr₃,hr₅,hr₆,hs'⟩ := last_residues h π hπ hf hd hc hg hw hu hv s hs
  have hb := star_zero h π hπ hf hd hc hu hr₅
  have hp := plane_zero h π hπ hf hd hc hw hr₃ s hs hs'
  obtain ⟨a,ha,ho⟩ := scale_exists f v
  obtain ⟨d,hval,i,j,l,hn⟩ := scale_array h hi hd hf hc ha ho
  have hm : orderOf (π.symm t.val) = 6 := by rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ht]
  have hl := hval.flip hc h π hπ t ht ha (by rw [ho];exact hr₆)
  exact hn (local_obstruction (hval.signs hc) (hval.sum hc)
    (fun i => hval.star (hb i)) (fun x => hval.plane (hp x)) (six_shape hm) hl i j l)

end Septic.CurveIndex
