import Septic.SurfaceRoots

/-! Записка 23, §6. Вычисление всех следов по первым шести
степенным суммам корней t⁷+t²+1. Вектор z домножен на 35. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {K : Type} [CommRing K] {T : (K → K) → K}

def scaled (u t : K) := 35*t^6-49*t^4+u*(35*t^5-49*t^3+25)

def poly (a b c d e f g t : K) :=
  a+b*t+c*t^2+d*t^3+e*t^4+f*t^5+g*t^6

structure Moments (T : (K → K) → K) : Prop where
  on_roots : ∀ {p q : K → K}, (∀ t, t^7+t^2+1 = 0 → p t = q t) → T p = T q
  eval : ∀ a b c d e f g, T (fun t => poly a b c d e f g t) = 7*a-5*f

def tr (x : Fin 7 → K) (f : K → K) :=
  f (x 0)+f (x 1)+f (x 2)+f (x 3)+f (x 4)+f (x 5)+f (x 6)

theorem moments (x : Fin 7 → K) (hx : ∀ i, (x i)^7+(x i)^2+1 = 0)
    (h₁ : tr x (fun t => t) = 0) (h₂ : tr x (fun t => t^2) = 0)
    (h₃ : tr x (fun t => t^3) = 0) (h₄ : tr x (fun t => t^4) = 0)
    (h₅ : tr x (fun t => t^5) = -5) (h₆ : tr x (fun t => t^6) = 0) :
    Moments (tr x) := by
  constructor
  · intro p q h
    unfold tr
    rw [h _ (hx 0),h _ (hx 1),h _ (hx 2),h _ (hx 3),h _ (hx 4),h _ (hx 5),h _ (hx 6)]
  · intro a b c d e f g
    calc
      _ = 7*a+b*tr x (fun t => t)+c*tr x (fun t => t^2)+d*tr x (fun t => t^3)+
          e*tr x (fun t => t^4)+f*tr x (fun t => t^5)+g*tr x (fun t => t^6) := by
        clear hx h₁ h₂ h₃ h₄ h₅ h₆
        unfold tr poly
        grind
      _ = _ := by rw [h₁,h₂,h₃,h₄,h₅,h₆]; grind

theorem sub_zero {p q : K} (h : p-q = 0) : p = q := by grind

theorem orthogonal_zero (h : Moments T) (u : K) :
    T (fun t => scaled u t) = 0 := by
  calc
    _ = T (fun t => poly
        (25*u)
        (0)
        (0)
        (-49*u)
        (-49)
        (35*u)
        (35) t) := by
      apply h.on_roots
      intro t ht
      unfold poly scaled
      grind
    _ = _ := by
      rw [h.eval]
      grind

theorem orthogonal_one (h : Moments T) (u : K) :
    T (fun t => t * scaled u t) = 0 := by
  calc
    _ = T (fun t => poly
        (-35)
        (25*u)
        (-35)
        (0)
        (-49*u)
        (-49)
        (35*u) t) := by
      apply h.on_roots
      intro t ht
      have he : t * scaled u t - poly
        (-35)
        (25*u)
        (-35)
        (0)
        (-49*u)
        (-49)
        (35*u) t =
          (t^7+t^2+1) * ((35)) := by
        clear ht
        unfold poly scaled
        grind
      rw [ht,Semiring.zero_mul] at he
      exact sub_zero he
    _ = _ := by
      rw [h.eval]
      grind

theorem orthogonal_two (h : Moments T) (u : K) :
    T (fun t => t^2 * scaled u t) = 0 := by
  calc
    _ = T (fun t => poly
        (-35*u)
        (-35)
        (-10*u)
        (-35)
        (0)
        (-49*u)
        (-49) t) := by
      apply h.on_roots
      intro t ht
      have he : t^2 * scaled u t - poly
        (-35*u)
        (-35)
        (-10*u)
        (-35)
        (0)
        (-49*u)
        (-49) t =
          (t^7+t^2+1) * ((35*t + 35*u)) := by
        clear ht
        unfold poly scaled
        grind
      rw [ht,Semiring.zero_mul] at he
      exact sub_zero he
    _ = _ := by
      rw [h.eval]
      grind

theorem norm_trace (h : Moments T) (u : K) :
    T (fun t => (scaled u t)^2) = 7*norm u := by
  calc
    _ = T (fun t => poly
        (625*u^2 - 4802*u + 1225)
        (3430*u^2 - 2401)
        (2058*u + 1225)
        (1029 - 245*u^2)
        (1960*u)
        (525*u^2 + 2205)
        (2401*u^2 - 700*u) t) := by
      apply h.on_roots
      intro t ht
      have he : (scaled u t)^2 - poly
        (625*u^2 - 4802*u + 1225)
        (3430*u^2 - 2401)
        (2058*u + 1225)
        (1029 - 245*u^2)
        (1960*u)
        (525*u^2 + 2205)
        (2401*u^2 - 700*u) t =
          (t^7+t^2+1) * ((1225*t^5 - 3430*t^3 + 2401*t - 1225) +
          (1225*t^3*u^2 - 6860*t^2*u - 3430*t*u^2 + 4802*u) +
          (2450*t^4*u)) := by
        clear ht
        unfold poly scaled
        grind
      rw [ht,Semiring.zero_mul] at he
      exact sub_zero he
    _ = _ := by
      rw [h.eval]
      unfold norm
      grind

theorem quadratic_trace (h : Moments T) (u b : K) :
    T (fun t => t*(35*b*t^2+scaled u t)^2) = 49*quad (-125) 490 (c₁ u) b := by
  calc
    _ = T (fun t => poly
        (3430*b - 2401*u^2 + 700*u)
        (-2450*b*u + 625*u^2 - 4802*u + 1225)
        (980*b + 1029*u^2 + 700*u - 2401)
        (-700*b*u + 2058*u + 1225)
        (-2450*b - 245*u^2 + 1029)
        (1225*b^2 + 1960*u)
        (-3430*b*u + 525*u^2 + 2205) t) := by
      apply h.on_roots
      intro t ht
      have he : t*(35*b*t^2+scaled u t)^2 - poly
        (3430*b - 2401*u^2 + 700*u)
        (-2450*b*u + 625*u^2 - 4802*u + 1225)
        (980*b + 1029*u^2 + 700*u - 2401)
        (-700*b*u + 2058*u + 1225)
        (-2450*b - 245*u^2 + 1029)
        (1225*b^2 + 1960*u)
        (-3430*b*u + 525*u^2 + 2205) t =
          (t^7+t^2+1) * ((-3430*b - 3430*t^4 - 1225*t - 700*u) +
          (1225*t^6 - 6860*t^3*u + 2401*t^2 + 2401*u^2) +
          (2450*b*t^2 + 2450*t^5*u + 1225*t^4*u^2 - 3430*t^2*u^2) +
          (2450*b*t*u + 4802*t*u)) := by
        clear ht
        unfold poly scaled
        grind
      rw [ht,Semiring.zero_mul] at he
      exact sub_zero he
    _ = _ := by
      rw [h.eval]
      unfold quad c₁
      grind

set_option maxHeartbeats 900000 in
theorem cubic_trace (h : Moments T) (u b : K) :
    T (fun t => (35*b*t^2+scaled u t)^3) = 7*quad (a₂ u) (b₂ u) (c₂ u) b := by
  calc
    _ = T (fun t => poly
        (180075*b^2*u - 55125*b*u^2 - 231525*b + 15625*u^3 - 144060*u^2 - 36750*u + 134456)
        (180075*b^2 - 252105*b*u^2 + 73500*b*u + 120050*u^3 + 36015*u - 42875)
        (51450*b^2*u + 10500*b*u^2 - 504210*b*u - 102900*b + 117649*u^3 - 41160*u^2 - 36750*u + 206486)
        (51450*b^2 + 108045*b*u^2 + 73500*b*u - 252105*b - 20825*u^3 + 352947*u^2 - 118335*u - 42875)
        (-36750*b^2*u + 216090*b*u + 128625*b - 134456*u^3 - 44100*u^2 + 352947*u - 65170)
        (-128625*b^2 - 25725*b*u^2 + 108045*b + 16625*u^3 - 403368*u^2 - 117600*u + 117649)
        (42875*b^3 + 205800*b*u + 108045*u^3 + 10500*u^2 - 403368*u - 94325) t) := by
      apply h.on_roots
      intro t ht
      have he : (35*b*t^2+scaled u t)^3 - poly
        (180075*b^2*u - 55125*b*u^2 - 231525*b + 15625*u^3 - 144060*u^2 - 36750*u + 134456)
        (180075*b^2 - 252105*b*u^2 + 73500*b*u + 120050*u^3 + 36015*u - 42875)
        (51450*b^2*u + 10500*b*u^2 - 504210*b*u - 102900*b + 117649*u^3 - 41160*u^2 - 36750*u + 206486)
        (51450*b^2 + 108045*b*u^2 + 73500*b*u - 252105*b - 20825*u^3 + 352947*u^2 - 118335*u - 42875)
        (-36750*b^2*u + 216090*b*u + 128625*b - 134456*u^3 - 44100*u^2 + 352947*u - 65170)
        (-128625*b^2 - 25725*b*u^2 + 108045*b + 16625*u^3 - 403368*u^2 - 117600*u + 117649)
        (42875*b^3 + 205800*b*u + 108045*u^3 + 10500*u^2 - 403368*u - 94325) t =
          (t^7+t^2+1) * ((-180075*t^9 - 117649*t^5 - 72030*t^2 - 134456) +
          (42875*t^11 - 42875*t^6 + 42875*t + 36750*u) +
          (231525*b + 252105*t^7 + 137200*t^4 + 144060*u^2) +
          (-360150*b*t^5 - 540225*t^8*u - 540225*t^7*u^2 - 352947*t^4*u) +
          (-180075*b^2*t - 180075*b^2*u - 180075*t^6*u^3 - 352947*t^3*u^2) +
          (-128625*b*t^2 - 117649*t^2*u^3 - 102900*t^2*u^2 - 120050*t*u^3) +
          (42875*t^8*u^3 - 36750*t^5*u + 49000*t^3*u^3 - 36015*t*u) +
          (128625*b*t^7 + 55125*b*u^2 + 128625*t^10*u + 55125*t^4*u^2) +
          (128625*b^2*t^3 + 252105*b*t^3 + 128625*t^9*u^2 + 154350*t^3*u) +
          (-720300*b*t^4*u + 756315*t^6*u + 756315*t^5*u^2 + 252105*t^4*u^3) +
          (128625*b^2*t^2*u + 128625*b*t^5*u^2 - 360150*b*t^3*u^2 - 73500*b*t*u) +
          (257250*b*t^6*u + 504210*b*t^2*u + 252105*b*t*u^2)) := by
        clear ht
        unfold poly scaled
        grind
      rw [ht,Semiring.zero_mul] at he
      exact sub_zero he
    _ = _ := by
      rw [h.eval]
      unfold quad a₂ b₂ c₂
      grind

theorem separate (h : Moments T) (u b : K)
    (h7 : ∀ w : K, 7*w = 0 → w = 0) (h49 : ∀ w : K, 49*w = 0 → w = 0)
    (hn : (56373175082792932565906250 : K) ≠ 0)
    (hu : T (fun t => (scaled u t)^2) = 0)
    (hq : T (fun t => t*(35*b*t^2+scaled u t)^2) = 0) :
    T (fun t => (35*b*t^2+scaled u t)^3) ≠ 0 := by
  rw [norm_trace h u] at hu
  rw [quadratic_trace h u b] at hq
  rw [cubic_trace h u b]
  exact fun hr => both_planes u b hn (h7 _ hu) (h49 _ hq) (h7 _ hr)

end Septic.SurfaceRoots
