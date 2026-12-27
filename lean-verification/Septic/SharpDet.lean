import Septic.SharpPencil
import Septic.SharpCubic
import Septic.PencilCubic

/-! Записка 41, §12. Проверка детерминантной кубики над
произвольным коммутативным кольцом. После устранения знаменателей
у четырёх коэффициентов появляется общий множитель 2c². -/
namespace Septic.Sharp

variable {R : Type} [CommRing R]

def detA (_U V : Mat3 R) := 2*V.det
def detB (U V : Mat3 R) := (U+V).det+(U-V).det-2*U.det
def detC (U V : Mat3 R) := (U+V).det-(U-V).det-2*V.det
def detD (U _V : Mat3 R) := 2*U.det

set_option maxHeartbeats 600000 in
theorem specialized_det (c s t : R) :
    (pencil 0 0 c s t).det = c^2 *
      (lead c*t^3+second c*s*t^2+third c*s^2*t+last c*s^3) := by
  simp [pencil,Matrix.det_fin_three,lead,second,third,last]
  ring

theorem specialized_coeffs (c : R) :
    let U := pencil 0 0 c 1 0
    let V := pencil 0 0 c 0 1
    detA U V = (2*c^2)*lead c ∧ detB U V = (2*c^2)*second c ∧
    detC U V = (2*c^2)*third c ∧ detD U V = (2*c^2)*last c := by
  intro U V
  have hp : U+V = pencil 0 0 c 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,V,pencil] <;> ring
  have hm : U-V = pencil 0 0 c 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,V,pencil] <;> ring
  unfold detA detB detC detD
  rw [hp,hm]
  simp only [U,V,specialized_det]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem coeffs_map {S : Type} [CommRing S] (φ : R →+* S) (U V : Mat3 R) :
    φ (detA U V) = detA (φ.mapMatrix U) (φ.mapMatrix V) ∧
    φ (detB U V) = detB (φ.mapMatrix U) (φ.mapMatrix V) ∧
    φ (detC U V) = detC (φ.mapMatrix U) (φ.mapMatrix V) ∧
    φ (detD U V) = detD (φ.mapMatrix U) (φ.mapMatrix V) := by
  simp only [detA,detB,detC,detD,map_mul,map_ofNat,RingHom.map_det,map_add,map_sub,and_self]

theorem specialize_pencil {S : Type} [CommRing S] (φ : R →+* S) {a b c : R}
    (ha : φ a = 0) (hb : φ b = 0) :
    let U := pencil a b c 1 0
    let V := pencil a b c 0 1
    φ (detA U V) = 2*(φ c)^2*lead (φ c) ∧ φ (detB U V) = 2*(φ c)^2*second (φ c) ∧
    φ (detC U V) = 2*(φ c)^2*third (φ c) ∧ φ (detD U V) = 2*(φ c)^2*last (φ c) := by
  intro U V
  have hh := coeffs_map φ U V
  simp only [U,V,pencil_map,ha,hb,map_one,map_zero] at hh
  rw [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  exact specialized_coeffs (φ c)

end Septic.Sharp
