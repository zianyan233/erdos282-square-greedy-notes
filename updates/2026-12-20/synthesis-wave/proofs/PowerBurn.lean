import OrbitTail

/-! # Exact prefix and stopping-time bound for the Power orbit

The bit hints accelerate integer root extraction. The kernel checks the
inequalities on the actual unreduced fractions. Rebuild with the large
natural-number setting recorded in verify.sh.
-/

namespace OMA.PowerBurn

open OMA.OrbitCheck OMA.OrbitTail Erdos282

def hints : List ℕ :=
  [44, 67, 100, 151, 226, 340, 509, 765, 1147, 1720,
   2579, 3870, 5805, 8708, 13061, 19595, 29392, 44087, 66132, 99199,
   148798, 223197, 334795, 502192, 753288, 1129931, 1694896, 2542345, 3813518, 5720276,
   8580414, 12870620, 19305931, 28958896, 43438343, 65157515, 97736274, 146604411, 219906616]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked : test powerEnd hints 0 1 (2^87:ℕ) = true := by decide +kernel

/-- Every zero requires at least 41 subtractions, indexed from zero. -/
theorem length {t : ℕ} (hz : greedyUnitFractionRem {d | IsSquare d} (1 / (2:ℚ)^87) t = 0) :
    41 ≤ t+1 := by
  by_contra! he
  have ht : t+1 < hints.length + 2 := by
    rw [show hints.length = 39 by decide]
    exact he
  apply nonzero power_tail hints (by decide) (by decide) checked ht
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  exact hz

end OMA.PowerBurn
