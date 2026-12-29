import Septic.HasseResultant

/-! Записка 55. §2, (3). Целочисленный сертификат Безу по модулю 17. Тождество работает и в кольце многочленов. -/
namespace Septic.HasseWitt
variable {R : Type} [CommRing R]

def disc17 (t : R) :=
  -8*t^42 - 3*t^33 + 3*t^31 + 3*t^28 + 5*t^25 - 4*t^24 + 8*t^23 + 7*t^22 - 8*t^20
    + t^19 - 3*t^18 + 7*t^17 - 2*t^16 + 7*t^14 + t^13 - 4*t^12 - 7*t^11 - 3*t^9 - 5*t^8
    + 2*t^7 + 7*t^6 + 6*t^5 - 6*t^3 + 5

def slope17 (t : R) :=
  4*t^41 + 3*t^32 + 8*t^30 - t^27 + 6*t^24 + 6*t^23 - 3*t^22 + t^21 - 7*t^19 + 2*t^18
    - 3*t^17 + 2*t^15 - 4*t^13 - 4*t^12 + 3*t^11 + 8*t^10 + 7*t^8 - 6*t^7 - 3*t^6 + 8*t^5
    - 4*t^4 - t^2

def bezoutLeft (t : R) :=
  -4*t^40 + 6*t^39 + 7*t^38 + 8*t^37 - t^36 + 2*t^35 - 2*t^34 + 2*t^33 + 4*t^32
    - 2*t^31 + 3*t^30 - 5*t^29 + t^28 + 3*t^27 - 5*t^26 + 8*t^25 - 7*t^24 - t^23 - t^22
    - 6*t^20 - 3*t^19 + 5*t^18 + 5*t^17 + t^16 - 8*t^15 + 4*t^14 - 3*t^13 + t^12 + 3*t^11
    + 2*t^10 - 8*t^9 + 8*t^8 + 5*t^7 + 5*t^6 + 2*t^5 + 7*t^4 + 6*t^3 - 6*t^2
    + 7

def bezoutRight (t : R) :=
  -8*t^41 - 5*t^40 - 3*t^39 - t^38 - 2*t^37 + 4*t^36 - 4*t^35 + 4*t^34 + 8*t^33 - t^32
    - 7*t^31 + 8*t^30 - 7*t^29 - t^28 - 6*t^27 + 8*t^26 + 3*t^25 - 6*t^24 - 4*t^23
    - 5*t^22 + 4*t^21 + 8*t^20 - 6*t^19 - 5*t^18 + 8*t^17 + 8*t^16 + 4*t^15 - 5*t^14
    - 3*t^13 - 6*t^12 - 4*t^11 - 6*t^10 + 4*t^9 - t^8 - 7*t^7 + 3*t^6 - 3*t^5 + 7*t^4
    - 2*t^3 + 2*t^2 + 5*t + 4

def correction (t : R) :=
  -4*t^81 - 4*t^80 - 4*t^79 - 5*t^72 - 2*t^71 - 5*t^70 - 2*t^69 + 2*t^68 - 2*t^67
    + 8*t^66 - 5*t^65 - t^63 + 6*t^62 + 2*t^61 + 12*t^60 - 7*t^59 + 3*t^58 + 3*t^57
    + 7*t^56 - 2*t^55 + t^53 - 7*t^52 - 2*t^51 - 2*t^50 - 11*t^49 - 4*t^48 - 3*t^47
    - 10*t^46 - 11*t^45 + 21*t^44 - 2*t^43 - 6*t^42 + 4*t^41 - 2*t^40 + 8*t^39 + t^38
    - 16*t^37 - 2*t^36 + 10*t^35 - 7*t^34 + t^33 - 4*t^32 + 24*t^31 + 7*t^30 - t^29
    - 5*t^28 + 5*t^27 + 5*t^26 + 16*t^25 - 2*t^24 - 2*t^23 + 5*t^22 - 2*t^21 - 5*t^20
    - 9*t^19 + t^18 + 4*t^17 - 7*t^16 - 16*t^15 + 10*t^14 + 4*t^12 + t^11 + 5*t^10 + 5*t^9
    - 4*t^8 - 3*t^7 + 3*t^6 + 6*t^5 + t^4 - t^3 - 2*t^2 + 2

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 10000 in
theorem bezout_certificate (t : R) :
    bezoutLeft t * disc17 t + bezoutRight t * slope17 t = 1 + 17 * correction t := by
  unfold bezoutLeft bezoutRight disc17 slope17 correction
  ring

theorem bezout (t : R) (h : (17:R) = 0) : IsCoprime (disc17 t) (slope17 t) :=
  ⟨bezoutLeft t,bezoutRight t,by rw [bezout_certificate,h,zero_mul,add_zero]⟩

end Septic.HasseWitt
