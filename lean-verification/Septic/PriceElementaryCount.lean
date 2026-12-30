import Septic.PriceElementaryNormalize

/-! Записка 58. §9. Ровно 720 геометрических точек общего проективного нуль-множества. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
namespace Elementary
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

open Cost
variable [CharZero D]

abbrev Solutions (D : Type) [Field D] := {u : Fin 6 → D // Common (chart u)}

theorem solutions_exist (D : Type) [Field D] [IsAlgClosed D] [CharZero D] :
    Nonempty (Solutions D) := by
  let p (i : Fin 6) : MvPolynomial (Fin 7) D := ∑ j, MvPolynomial.X j ^ (i.val+1)
  have he (v : Fin 7 → D) (i : Fin 6) :
      MvPolynomial.aeval v (p i) = ∑ j, v j ^ (i.val+1) := by
    simp only [p,map_sum,map_pow,MvPolynomial.aeval_X]
  have hz (i : Fin 6) : MvPolynomial.aeval (0 : Fin 7 → D) (p i) = 0 := by
    rw [he];simp
  obtain ⟨x,hn,hx⟩ := common_zero p hz (by decide)
  have hm : Common x := (common_iff _).mpr fun j => (he x j).symm.trans (hx j)
  exact ⟨⟨tail x,(chart_iff _).mpr (normalize hm hn).2⟩⟩

theorem enumerate (u : Solutions D) :
    ∃ b : Equiv.Perm (Fin 6) ≃ Solutions D, ∀ p, (b p).val = u.val ∘ p := by
  have hu := (chart_iff _).mp u.property
  have hi := hu.injective (by decide)
  let f (p : Equiv.Perm (Fin 6)) : Solutions D := ⟨u.val ∘ p,(chart_iff _).mpr (by
    intro j
    exact (Equiv.sum_comp p (fun i => u.val i ^ (j.val+1))).trans (hu j))⟩
  have hf : Function.Injective f := by
    intro p q hh
    exact Equiv.ext fun i => hi (congrFun (congrArg Subtype.val hh) i)
  have hs : Function.Surjective f := by
    intro v
    have hv := (chart_iff _).mp v.property
    obtain ⟨p,hp⟩ := hv.permute hu (hv.injective (by decide))
    exact ⟨p,Subtype.ext (funext hp)⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hs⟩,fun _ => rfl⟩

theorem count (D : Type) [Field D] [CharZero D] [IsAlgClosed D] :
    Finite (Solutions D) ∧ Nat.card (Solutions D) = 720 := by
  obtain ⟨u⟩ := solutions_exist D
  obtain ⟨b,_⟩ := enumerate u
  exact ⟨Finite.of_equiv _ b,by rw [← Nat.card_congr b,Nat.card_perm,Nat.card_fin];decide⟩

end Elementary

end Septic.Price
