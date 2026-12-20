import OrbitTail

/-! # Exact prefix and stopping-time bound for the Half orbit

The bit hints accelerate integer root extraction. The kernel checks the
inequalities on the actual unreduced fractions. Rebuild with the large
natural-number setting recorded in verify.sh.
-/

namespace OMA.HalfBurn

open OMA.OrbitCheck OMA.OrbitTail Erdos282

def hints : List ℕ :=
  [2, 2, 3, 3, 3, 4, 6, 10, 16, 25,
   38, 57, 86, 128, 193, 288, 432, 647, 971, 1457,
   2185, 3277, 4916, 7373, 11060, 16589, 24884, 37327, 55990, 83985,
   125979, 188968, 283452, 425178, 637766, 956654, 1434980, 2152469, 3228703, 4843055,
   7264582, 10896872, 16345309, 24517963, 36776944, 55165416, 82748123, 124122185, 186183277]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked : test halfEnd hints 0 1 2 = true := by decide +kernel

/-- Every zero requires at least 53 subtractions, indexed from zero. -/
theorem length {t : ℕ} (hz : greedyUnitFractionRem {d | IsSquare d} (1 / 2) t = 0) :
    53 ≤ t+1 := by
  by_contra! he
  have ht : t+1 < hints.length + 4 := by
    rw [show hints.length = 49 by decide]
    exact he
  apply nonzero half_tail hints (by decide) (by decide) checked ht
  rw [Nat.cast_one, Nat.cast_ofNat]
  exact hz

end OMA.HalfBurn
