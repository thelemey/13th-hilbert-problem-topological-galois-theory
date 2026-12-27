import Septic.SixColumns
import Septic.RootEquation

/-! Записка 43, §7. Квадратичная скорость извлечённых корней
исключает всякое ненулевое направление на алгебраическом замыкании. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra M Ω]
    [Algebra k Ω] [IsScalarTower k M Ω] [CharZero k] [CharZero Ω] [IsAlgClosed k]
    [Algebra.IsAlgebraic M Ω] {D : IntermediateField k M}
    {t : Label → M} {p q : M} {w : Label → Ω}

theorem root_rigid (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (hw : ∀ i, w i ^ 2 = moving (algebraMap M Ω p) (algebraMap M Ω q)
      (algebraMap M Ω (t i)))
    (hs : SeparateSigns M (fun i => w i * (algebraMap M Ω (t i) - algebraMap M Ω q)))
    (d : Derivation k Ω Ω) (hv : QuadraticVelocity d w) : d = 0 := by
  let j := IsScalarTower.toAlgHom k M Ω
  let P := algebraMap M Ω p
  let Q := algebraMap M Ω q
  have hn : P-Q ≠ 0 := sub_ne_zero.mpr ((algebraMap M Ω).injective.ne
    (sub_ne_zero.mp (moving_distinct hq)))
  have hq' (i) : algebraMap M Ω (t i) - Q ≠ 0 := sub_ne_zero.mpr
    ((algebraMap M Ω).injective.ne (sub_ne_zero.mp (second_pole hq (ht i))))
  obtain ⟨A,B,C,h⟩ := hv
  obtain ⟨b,_,hvel⟩ := mapped_velocities hd ht j
  obtain ⟨m,hm'⟩ := hvel d
  let U := Q*d P - P*d Q - 2*B*P*Q
  let V := d Q - d P + 2*B*(P+Q)
  let W := -2*B
  have he (i) : ((-2*Q*A - 2*P*C) + (2*A+2*C)*algebraMap M Ω (t i))*
      (w i*(algebraMap M Ω (t i)-Q)) =
      (P-Q)*d (algebraMap M Ω (t i)) + U + V*algebraMap M Ω (t i) + W*algebraMap M Ω (t i)^2 :=
    root_equation (hw i) (hq' i) d (h i)
  obtain ⟨ha,hc⟩ := kill_signed_part hs hi (b := b) (A := -2*Q*A-2*P*C)
    (B := 2*A+2*C) (L := (P-Q)*m) (U := U) (V := V) (W := W) (fun i => by
      rw [mul_assoc (P-Q) m,← show d (algebraMap M Ω (t i)) =
        m * algebraMap M Ω (b i) from hm' i]
      exact he i)
  simp only [ha,hc,zero_mul,zero_add] at he
  have hvel' : QuadraticVelocity d (j ∘ t) := by
    refine ⟨-U/(P-Q),-V/(P-Q),-W/(P-Q),fun i => ?_⟩
    change d (algebraMap M Ω (t i)) = -U/(P-Q) + -V/(P-Q)*algebraMap M Ω (t i) +
      -W/(P-Q)*algebraMap M Ω (t i)^2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff hn]
    linear_combination -(he i)
  have hk := mapped_kills_curve hd ht hi r j d hvel'
  have hz (i) : d (algebraMap M Ω (t i)) = 0 := hk _ (ht i)
  simp only [hz,mul_zero,zero_add] at he
  obtain ⟨hu,hv',hw'⟩ := quadratic_zero ((algebraMap M Ω).injective.comp hi)
    (U := U) (V := V) (W := W) (fun i => (he i).symm)
  have hb : B = 0 := (mul_eq_zero.mp hw').resolve_left (neg_ne_zero.mpr two_ne_zero)
  unfold U at hu
  unfold V at hv'
  rw [hb] at hu hv'
  apply external_mapped_zero hd hm hp hq d hk
  · apply (mul_eq_zero.mp _).resolve_left hn
    change (P-Q)*d P = 0
    linear_combination -hu - P*hv'
  · apply (mul_eq_zero.mp _).resolve_left hn
    change (P-Q)*d Q = 0
    linear_combination -hu - Q*hv'

end Septic
