import Septic.CurveIndexArcTail

/-! Записка 04. §2, лемма 3. Симметрия восстанавливающей кубики и функториальность по кольцу коэффициентов. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {q : Fin 4 → R}
    {w : Fin 3 → R} {f : R →+* R} {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)}

theorem head_permute [IsDomain R] [CharZero R] (q : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    headA (q ∘ π) = headA q ∧ headB (q ∘ π) = headB q ∧ headD (q ∘ π) = headD q := by
  have ha : headA (q ∘ π) = headA q := Equiv.sum_comp π q
  have hs (n : ℕ) : ∑ i, (q ∘ π) i ^ n = ∑ i, q i ^ n := Equiv.sum_comp π (fun i => q i ^ n)
  refine ⟨ha,mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num) ?_,
    mul_left_cancel₀ (show (6:R) ≠ 0 by norm_num) ?_⟩
  · rw [headB_eq,headB_eq,ha,hs]
  rw [headD_eq,headD_eq,ha,hs,hs]

theorem tail_map (f : R →+* S) (q : Fin 4 → R) (z : R) :
    f (tailEquation q z) = tailEquation (f ∘ q) (f z) := by
  obtain ⟨a,b,d⟩ := head_map f q
  rw [tailEquation,tailEquation,auxCubic_map,a,b,d]

theorem tail_permute [IsDomain R] [CharZero R] (hf : ∀ i, f (q i) = q (π i)) (z : R) :
    f (tailEquation q z) = tailEquation q (f z) := by
  have he : f ∘ q = q ∘ π := funext hf
  obtain ⟨a,b,d⟩ := head_permute q π
  rw [tail_map,he,tailEquation,a,b,d,tailEquation]

end Septic.CurveIndex
