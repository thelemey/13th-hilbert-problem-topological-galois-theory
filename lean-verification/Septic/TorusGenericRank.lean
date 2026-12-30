import Septic.TorusEven
import Septic.TorusTranslations

/-! Записка 57. §§2,4. Пары и четвёрки корней для общего уравнения. -/
namespace Septic.Torus
open scoped Classical

theorem generic_axes (k : Type) [Field k] (n : ℕ) : Axes k (trivialWeight n) (n/2) := by
  let e : Fin n ≃ Layout (n/2) 1 (n%2) := Fintype.equivOfCardEq (by
    simp only [Layout,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,bits_card,pow_one]
    omega)
  simpa only [Nat.mul_one] using layout_axes e (trivialWeight n) k (fun _ _ => rfl)

theorem oriented_axes (k : Type) [Field k] (n : ℕ) : Axes k (orientation n) (2*(n/4)) := by
  let e : Fin n ≃ Layout (n/4) 2 (n%4) := Fintype.equivOfCardEq (by
    simp only [Layout,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,bits_card,
      show (2:ℕ)^2 = 4 from rfl]
    omega)
  rw [Nat.mul_comm]
  exact layout_axes e (orientation n) k (fun z b => orientation_even z _ (even_translate e b))

end Septic.Torus
