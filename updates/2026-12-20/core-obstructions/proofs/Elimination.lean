import Mathlib

/-!
# Two rational coefficient conditions for the (3,5,3,6) block

The cofactors below are polynomial certificates. Lean verifies the identities
by ring normalization, independently of how the coefficients were found.
-/

namespace SqElim

set_option maxHeartbeats 8000000

def f1 (a b : ℚ) : ℚ :=
  -8*a*(6*b - 1)

def f2 (a b q : ℚ) : ℚ :=
  8*(6*a^2*b^2 + 24*b^3*q + 2*b^2*q - 6*b*q + q)

def f3 (a b q : ℚ) : ℚ :=
  -8*a*(-4*a^2*b^3 + 6*a^2*b^2 + 48*b^4*q + 60*b^3*q - 58*b^2*q + 14*b*q - q)

def f4 (a b q : ℚ) : ℚ :=
  48*a^4*b^4 - 64*a^4*b^3 + 48*a^4*b^2 - 384*a^2*b^5*q + 1248*a^2*b^4*q - 672*a^2*b^3*q + 96*a^2*b^2*q + 768*b^6*q^2 + 1152*b^5*q^2 - 1616*b^4*q^2 + 608*b^3*q^2 - 72*b^2*q^2 - 4*b*q^2 + q^2

def f5 (a b q : ℚ) : ℚ :=
  a*(96*a^4*b^5 - 144*a^4*b^4 + 96*a^4*b^3 - 48*a^4*b^2 - 768*a^2*b^6*q + 1600*a^2*b^5*q - 1632*a^2*b^4*q + 704*a^2*b^3*q - 96*a^2*b^2*q + 1536*b^7*q^2 - 6144*b^6*q^2 + 5088*b^5*q^2 - 1232*b^4*q^2 - 208*b^3*q^2 + 144*b^2*q^2 - 22*b*q^2 + q^2)

def f6 (a b q : ℚ) : ℚ :=
  -2*b^2*(-112*a^6*b^4 + 192*a^6*b^3 - 144*a^6*b^2 + 64*a^6*b - 24*a^6 + 960*a^4*b^5*q - 1968*a^4*b^4*q + 1808*a^4*b^3*q - 1048*a^4*b^2*q + 368*a^4*b*q - 48*a^4*q - 2304*a^2*b^6*q^2 + 5760*a^2*b^5*q^2 - 6672*a^2*b^4*q^2 + 4512*a^2*b^3*q^2 - 1752*a^2*b^2*q^2 + 348*a^2*b*q^2 - 27*a^2*q^2 + 1024*b^7*q^3 - 3840*b^6*q^3 + 5568*b^5*q^3 - 4176*b^4*q^3 + 1776*b^3*q^3 - 432*b^2*q^3 + 56*b*q^3 - 3*q^3)

def f7 (a b q : ℚ) : ℚ :=
  -2*a*b^2*(-288*a^6*b^5 + 560*a^6*b^4 - 480*a^6*b^3 + 240*a^6*b^2 - 80*a^6*b + 24*a^6 + 2688*a^4*b^6*q - 5856*a^4*b^5*q + 5712*a^4*b^4*q - 3312*a^4*b^3*q + 1320*a^4*b^2*q - 384*a^4*b*q + 48*a^4*q - 7680*a^2*b^7*q^2 + 18432*a^2*b^6*q^2 - 19808*a^2*b^5*q^2 + 12560*a^2*b^4*q^2 - 5520*a^2*b^3*q^2 + 1760*a^2*b^2*q^2 - 338*a^2*b*q^2 + 27*a^2*q^2 + 6144*b^8*q^3 - 15872*b^7*q^3 + 15744*b^6*q^3 - 8352*b^5*q^3 + 3120*b^4*q^3 - 1056*b^3*q^3 + 288*b^2*q^3 - 46*b*q^3 + 3*q^3)

def obstruction (b : ℚ) : ℚ :=
  8192*b^12 - 12288*b^11 - 4416*b^10 + 17344*b^9 - 9312*b^8 - 2064*b^7 + 4084*b^6 - 1488*b^5 - 42*b^4 + 260*b^3 - 141*b^2 + 42*b - 9

def left (a b q : ℚ) : ℚ :=
  -8*a^4*(36*b^5 - 70*b^4 + 60*b^3 - 30*b^2 + 10*b - 3)*(24576*b^14 - 86016*b^13 + 101120*b^12 - 8960*b^11 - 110016*b^10 + 141376*b^9 - 79696*b^8 + 5904*b^7 + 22756*b^6 - 17056*b^5 + 6630*b^4 - 1732*b^3 + 361*b^2 - 66*b + 9) + 8*a^2*q*(4*b - 1)*(1179648*b^19 - 6389760*b^18 + 14592000*b^17 - 17267712*b^16 + 7434240*b^15 + 10012160*b^14 - 22516864*b^13 + 22688000*b^12 - 13847840*b^11 + 4241824*b^10 + 1077064*b^9 - 2249396*b^8 + 1576924*b^7 - 738026*b^6 + 256790*b^5 - 68977*b^4 + 14678*b^3 - 2502*b^2 + 324*b - 27) - q^2*(4*b - 1)^2*(2359296*b^19 - 12582912*b^18 + 26566656*b^17 - 25669632*b^16 + 862208*b^15 + 29377536*b^14 - 40857600*b^13 + 30301184*b^12 - 12248064*b^11 + 121728*b^10 + 3514848*b^9 - 2812080*b^8 + 1453272*b^7 - 597068*b^6 + 201660*b^5 - 54642*b^4 + 11830*b^3 - 2103*b^2 + 288*b - 27)

def right (a b q : ℚ) : ℚ :=
  8*a^4*(14*b^4 - 24*b^3 + 18*b^2 - 8*b + 3)*(24576*b^14 - 86016*b^13 + 101120*b^12 - 8960*b^11 - 110016*b^10 + 141376*b^9 - 79696*b^8 + 5904*b^7 + 22756*b^6 - 17056*b^5 + 6630*b^4 - 1732*b^3 + 361*b^2 - 66*b + 9) - 8*a^2*q*(4*b - 1)*(393216*b^18 - 2113536*b^17 + 4776960*b^16 - 5627904*b^15 + 2442496*b^14 + 3316096*b^13 - 7578560*b^12 + 7655456*b^11 - 4524016*b^10 + 1137656*b^9 + 624308*b^8 - 866140*b^7 + 518090*b^6 - 204614*b^5 + 59047*b^4 - 13226*b^3 + 2376*b^2 - 324*b + 27) + q^2*(2*b - 1)*(4*b - 1)^2*(196608*b^17 - 1179648*b^16 + 2820096*b^15 - 3183616*b^14 + 627712*b^13 + 3081728*b^12 - 4807424*b^11 + 3776384*b^10 - 1577408*b^9 - 37568*b^8 + 543416*b^7 - 405284*b^6 + 175916*b^5 - 53438*b^4 + 12410*b^3 - 2331*b^2 + 324*b - 27)

theorem certificate (a b q : ℚ) :
    a * left a b q * f6 a b q + right a b q * f7 a b q =
    512*a*q^5*b^6*(2*b-1)^3*(4*b-1)^5*obstruction b := by
  unfold left right f6 f7 obstruction
  ring

def hom {R : Type*} [CommRing R] (b y : R) : R :=
  8192*b^12 - 12288*b^11*y - 4416*b^10*y^2 + 17344*b^9*y^3 - 9312*b^8*y^4 - 2064*b^7*y^5 + 4084*b^6*y^6 - 1488*b^5*y^7 - 42*b^4*y^8 + 260*b^3*y^9 - 141*b^2*y^10 + 42*b*y^11 - 9*y^12

theorem residue (m n : ZMod 7) (e : hom m n = 0) : m = 0 ∧ n = 0 := by
  have check : ∀ u v : ZMod 7, hom u v = 0 → u = 0 ∧ v = 0 := by decide
  exact check m n e

theorem noRoot (b : ℚ) : obstruction b ≠ 0 := by
  intro bad
  have z : hom b.num (b.den:ℤ) = 0 := by
    apply Int.cast_injective (α := ℚ)
    unfold hom
    push_cast
    rw [← b.mul_den_eq_num]
    unfold obstruction at bad
    linear_combination (b.den:ℚ)^12 * bad
  have r := congrArg (Int.cast : ℤ → ZMod 7) z
  unfold hom at r
  push_cast at r
  obtain ⟨m,n⟩ := residue (b.num:ZMod 7) (b.den:ZMod 7) r
  obtain ⟨A,B,e⟩ := b.isCoprime_num_den
  have h := congrArg (Int.cast : ℤ → ZMod 7) e
  push_cast at h
  rw [m,n] at h
  simp only [mul_zero,add_zero] at h
  exact (by decide : (0:ZMod 7) ≠ 1) h

theorem eliminate {a b q : ℚ} (nq : q ≠ 0) (l : 0 < 1-4*b)
    (h : f6 a b q = 0) (g : f7 a b q = 0) : b = 0 := by
  have u : 2*b-1 ≠ 0 := by linarith
  have v : 4*b-1 ≠ 0 := by linarith
  by_contra ne
  by_cases az : a = 0
  · subst a
    have e : -2*b^2*q^3*(2*b-3)*(2*b-1)^3*(4*b-1)^3 = 0 := by
      unfold f6 at h
      linear_combination h
    have w : 2*b-3 ≠ 0 := by linarith
    exact absurd e (by repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | norm_num)
  have id := certificate a b q
  rw [h,g,mul_zero,mul_zero,add_zero] at id
  have r := noRoot b
  exact absurd id.symm (by repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | norm_num)

end SqElim

#print axioms SqElim.certificate
#print axioms SqElim.residue
#print axioms SqElim.noRoot
#print axioms SqElim.eliminate
