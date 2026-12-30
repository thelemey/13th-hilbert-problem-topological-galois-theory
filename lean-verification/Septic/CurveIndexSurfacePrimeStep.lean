import Septic.CurveIndexSurfaceSeparation
import Septic.CurveIndexSurfaceScale
import Septic.CurveIndexSurfacePrefix

/-! Записка 04. §7. Простота идеала с одним уравнением меньше. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

theorem prefix_prime_step (hr : 0 < r) (hp : (prefixIdeal k (m+r) (m+1)).IsPrime) :
    (prefixIdeal k (m+r) m).IsPrime := by
  rw [prefix_next] at hp
  apply prime_by_cut hp (fun _ h => tail_avoids hr (m:=m) h)
    (homothety (coneIdeal k m r)).toRingHom (homothety_ker k m r)
  change Polynomial.X ∣ homothety (coneIdeal k m r) _
  rw [homothety_esymm,pow_succ',mul_assoc]
  exact dvd_mul_right _ _

theorem prefix_prime_below {d : ℕ} (hm : m < n)
    (hp : (prefixIdeal k n m).IsPrime) (hd : d ≤ m) : (prefixIdeal k n d).IsPrime := by
  induction m generalizing n with
  | zero => simpa [Nat.eq_zero_of_le_zero hd] using hp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hd with rfl | hl
    · exact hp
    apply ih (by omega) _ (by omega)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
    exact prefix_prime_step (by omega) hp

end Septic.CurveIndex
