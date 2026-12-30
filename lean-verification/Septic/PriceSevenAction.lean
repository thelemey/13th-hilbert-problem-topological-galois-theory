import Septic.PriceStandard
import Septic.PriceOrbitDegree

/-! Записка 58. §9. Получение длин орбит из точного действия и цикличности инерций. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D}
open Equiv MulAction Ninety Pic
open scoped Septic.Ninety
variable {F : IntermediateField k D} [FiniteDimensional F D] [IsAlgClosed k] [CharZero k]
    {φ : (D ≃ₐ[F] D) →* Perm (Fin 7)} {alt : Bool}

theorem lengths_from_action (h : CurveField k D) (hi : Function.Injective φ)
    (hs : alt = true → ∀ g, Perm.sign (φ g) = 1) :
    SevenLengths (D ≃ₐ[F] D) (Point k D) alt (Nat.card (D ≃ₐ[F] D)) := by
  intro w
  obtain ⟨g,hg⟩ := generator (D:=F) (w:=w) h
  let ψ := φ.comp (inertia F w).subtype
  have he : orderOf (ψ g) = Nat.card (inertia F w) :=
    (orderOf_injective ψ (hi.comp Subtype.val_injective) g).trans hg
  refine ⟨orderOf (ψ g),cycle_orders _ (fun ht => hs ht _),?_⟩
  rw [he]
  exact orbit_card F w

omit [FiniteDimensional F D] [IsAlgClosed k] [CharZero k] in
theorem signed_action (hx : ∀ i, x i ∈ divisorSpace k f)
    (hf : ∀ (g : D ≃ₐ[F] D) (w : Place k D), f (g • w).val = f w.val)
    (hσ : ∀ g : D ≃ₐ[F] D, (∀ i, g (x i) = x (φ g i)) ∨ (∀ i, g (x i) = -x (φ g i))) :
    SignedCoordinates (k:=k) (D ≃ₐ[F] D) f x := by
  refine ⟨hx,hf,fun g w => ?_⟩
  rcases hσ g.symm with hp|hp
  · exact ⟨g.symm.toAlgHom.toRingHom,φ g.symm,1,fun _ => rfl,map_one _,fun i =>
      (hp i).trans (one_mul _).symm⟩
  exact ⟨g.symm.toAlgHom.toRingHom,φ g.symm,-1,fun _ => rfl,by rw [w.val.map_neg,map_one],
    fun i => (hp i).trans (neg_one_mul _).symm⟩

theorem standard_bound [CharZero D] (h : CurveField k D)
    (hi : Function.Injective φ) (hs : alt = true → ∀ g, Perm.sign (φ g) = 1)
    (hb : Nat.card (D ≃ₐ[F] D) = if alt then 2520 else 5040)
    (hd : Degree k f m) (hp : 0 < m) (hx : ∀ i, x i ∈ divisorSpace k f)
    (hf : ∀ (g : D ≃ₐ[F] D) (w : Place k D), f (g • w).val = f w.val)
    (hσ : ∀ g : D ≃ₐ[F] D, (∀ i, g (x i) = x (φ g i)) ∨ (∀ i, g (x i) = -x (φ g i)))
    (hz : ∀ i, x i ≠ 0) {i j : Fin 7} (ht : Transcendental k (x i / x j)) :
    (if alt then 60 else 120) ≤ m := by
  have he := lengths_from_action h hi hs
  rw [hb] at he
  have hu := signed_action hx hf hσ
  cases alt
  · exact s7_standard h hd hp hu he hz ht
  exact a7_standard h hd hp hu he (hz j) ht

end Septic.Price
