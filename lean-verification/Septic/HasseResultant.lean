import Septic.HasseCubic

/-! Записка 55. §2, (3). Явная формула над ℤ. Вычисление дискриминанта сведено к произведению по трём корням. -/
namespace Septic.HasseWitt
variable {R : Type} [CommRing R]

def scaled (t x : R) := x^7 + t*(4*t)^4*x^3 + t*(4*t)^5*x^2 + t^6*(4*t)^6*x + (4*t)^7

def auxiliary (t : R) := cubic (5*t) (24*t^7) (112*t^2)

def coeffA (t : R) :=
  -8640*t^15 + 12000*t^10 + 5376*t^9 - 256*t^6 - 3125*t^5 - 8400*t^4

def coeffB (t : R) :=
  -13824*t^21 + 43200*t^16 - 2048*t^12 - 15000*t^11 - 53760*t^10 + 14000*t^5
    + 12544*t^4

def coeffC (t : R) :=
  -64512*t^16 + 201600*t^11 - 12288*t^7 - 70000*t^6 - 125440*t^5

def disc (t : R) :=
  -46656*t^42 - 13824*t^33 + 381024*t^31 + 43200*t^28 - 444528*t^25 - 1024*t^24
    - 22500*t^23 + 32256*t^22 - 926100*t^20 + 256*t^19 + 3125*t^18 - 184800*t^17
    - 94080*t^16 + 1728720*t^14 + 4608*t^13 + 96250*t^12 + 403760*t^11 + 600250*t^9
    - 807760*t^8 - 19412*t^7 - 116375*t^6 - 197568*t^5 - 840350*t^3
    - 823543

set_option maxHeartbeats 1300000 in
theorem remainder (t x : R) (hx : auxiliary t x = 0) :
    scaled t x = coeffA t*x^2 + coeffB t*x + coeffC t := by
  unfold auxiliary cubic at hx
  unfold scaled coeffA coeffB coeffC
  linear_combination (576*t^14 - 1800*t^9 + 256*t^5 + 625*t^4 + 1120*t^3 - 5*t*x^3 + x^4 + x^2*(-24*t^7
    + 25*t^2) + x*(240*t^8 - 125*t^3 - 112*t^2)) * hx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem disc_norm (t : R) :
    tripleNorm (-(5*t)) (24*t^7) (-(112*t^2)) (coeffA t) (coeffB t) (coeffC t) =
      (4*t)^14 * disc t := by
  unfold tripleNorm coeffA coeffB coeffC disc
  ring

end Septic.HasseWitt
