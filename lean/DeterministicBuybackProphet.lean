import Mathlib

/-! Exact algebra for the cancellation-cost prophet inequalities.
The probabilistic reductions and the identification of the hard family are in the paper. -/

namespace DeterministicBuybackProphet

noncomputable def two (f : ℝ) : ℝ := (1 + f) / (1 + 2*f)
noncomputable def randomTwo (f : ℝ) : ℝ := (2 + 3*f) / (2 + 4*f)
noncomputable def three (f : ℝ) : ℝ :=
  (1 + f) * (1 + Real.sqrt (f*(2-f))) /
    (1 + 3*f + (1+f)*Real.sqrt (f*(2-f)))

theorem thresholdGap : (32/49 : ℚ) < 2/3 := by norm_num

theorem randomTwoMean (f : ℝ) (hf : 0 ≤ f) :
    randomTwo f = (1 + two f) / 2 := by
  unfold randomTwo two
  field_simp
  ring

theorem randomTwoBounds (f : ℝ) (hf : 0 ≤ f) :
    3/4 < randomTwo f ∧ randomTwo f ≤ 1 := by
  unfold randomTwo
  have hd : 0 < 2 + 4*f := by positivity
  constructor
  · apply (lt_div_iff₀ hd).2
    linarith
  · apply (div_le_iff₀ hd).2
    linarith

theorem randomTwoStrict (f : ℝ) (hf : 0 < f) :
    two f < randomTwo f ∧ randomTwo f < 1 := by
  rw [randomTwoMean f hf.le]
  have h : two f < 1 := by
    unfold two
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  constructor <;> linarith

theorem freeCancellation : two 0 = 1 ∧ randomTwo 0 = 1 ∧ three 0 = 1 := by
  norm_num [two, randomTwo, three]

theorem unitCost : three 1 = two 1 ∧ two 1 = 2/3 ∧ randomTwo 1 = 5/6 := by
  norm_num [two, randomTwo, three]

/-- The radical locates the larger stationary point strictly inside the feasible interval. -/
theorem radicalRange (f : ℝ) (h0 : 0 < f) (h1 : f < 1) :
    f < Real.sqrt (f*(2-f)) ∧ Real.sqrt (f*(2-f)) < 1 := by
  have hr := Real.sq_sqrt (mul_nonneg h0.le (show 0 ≤ 2-f by linarith))
  have hs := Real.sqrt_nonneg (f*(2-f))
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0.le hs),
      mul_pos h0 (sub_pos.mpr h1)]
  · by_contra! h
    nlinarith [sq_pos_of_pos (sub_pos.mpr h1),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs (show (0:ℝ) ≤ 1 by norm_num))]

theorem threeStrict (f : ℝ) (h0 : 0 < f) (h1 : f < 1) :
    0 < three f ∧ three f < two f := by
  have hs := (radicalRange f h0 h1).2
  unfold three two
  constructor
  · positivity
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (mul_pos (show 0 < 1+f by positivity) h0) (sub_pos.mpr hs)]

noncomputable def bestLevel (f : ℝ) : ℝ := (f + 2 + Real.sqrt (f*(2-f))) / 2

theorem stationary (f : ℝ) (h0 : 0 < f) (h1 : f < 1) :
    1 + f < bestLevel f ∧
    2*(bestLevel f)^2 - 2*(f+2)*bestLevel f + f^2 + f + 2 = 0 := by
  have hs := (radicalRange f h0 h1).1
  have hr := Real.sq_sqrt (mul_nonneg h0.le (show 0 ≤ 2-f by linarith))
  unfold bestLevel
  constructor <;> nlinarith

/-- Scaled benchmark of the last surviving three-arrival family. -/
noncomputable def den (f b : ℝ) : ℝ := (1+f)*(b-1)*b + f*(b-1-b*f)
noncomputable def num (f b : ℝ) : ℝ := (1+f)*(b-1)*(b-f)

theorem denPositive (f b : ℝ) (h0 : 0 < f) (hb : 1+f ≤ b) :
    0 < den f b := by
  have hfac : den f b = f*(1+2*f) + (b-(1+f))*((1+f)*b+2*f) := by
    unfold den
    ring
  have hb0 : 0 ≤ b := by linarith
  rw [hfac]
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hb) (by positivity))

/-- Exact square remainder after multiplying by the denominator of C. -/
theorem threeSquare (f b : ℝ) (h0 : 0 < f) (h1 : f < 1) :
    let s := Real.sqrt (f*(2-f))
    (1+3*f+(1+f)*s)*num f b - (1+f)*(1+s)*den f b =
      2*f*(1+f)*(b-bestLevel f)^2 := by
  dsimp only
  have hs := Real.sq_sqrt (mul_nonneg h0.le (show 0 ≤ 2-f by linarith))
  unfold bestLevel num den
  linear_combination -f*(1+f)/2 * hs

theorem threeMinimum (f b : ℝ) (h0 : 0 < f) (h1 : f < 1) (hb : 1+f ≤ b) :
    three f ≤ num f b / den f b := by
  unfold three
  apply (div_le_div_iff₀ (by positivity) (denPositive f b h0 hb)).2
  have hs := threeSquare f b h0 h1
  dsimp only at hs
  nlinarith [mul_nonneg (show 0 ≤ 2*f*(1+f) by positivity) (sq_nonneg (b-bestLevel f))]

theorem threeAttains (f : ℝ) (h0 : 0 < f) (h1 : f < 1) :
    three f = num f (bestLevel f) / den f (bestLevel f) := by
  have hd := denPositive f _ h0 (stationary f h0 h1).1.le
  have hs := threeSquare f (bestLevel f) h0 h1
  dsimp only at hs
  unfold three
  apply (div_eq_div_iff (by positivity) hd.ne').2
  nlinarith

/-- Denominator bound at the crossing on the edge with no top atom. -/
theorem threeEdge (r b p : ℝ) (hr : 1 < r) (hb : 1 ≤ b) (hbr : b ≤ r)
    (hp : p < 1) :
    let t := (1-p*b)/(r*(1-p))
    let D₀ := 1+p*(b-1)
    let D := D₀+t*(r-D₀)
    D ≤ 2-1/r := by
  dsimp only
  have hr0 : 0 < r := by linarith
  have hden : 0 < r*(1-p) := mul_pos hr0 (sub_pos.mpr hp)
  have hid : r*(1-p)*(2-1/r-((1+p*(b-1))+
      ((1-p*b)/(r*(1-p)))*(r-(1+p*(b-1))))) = p^2*(r-b)*(b-1) := by
    field_simp [hr0.ne', (sub_pos.mpr hp).ne']
    ring
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hbr)) (sub_nonneg.mpr hb)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hden).mp (hid.symm ▸ hpos))

/-- Nonnegative numerators at the two breakpoints of the crossing-support game. -/
theorem crossingSmall (f x : ℝ) (hf : 0 < f) (hxf : x ≤ f) :
    0 ≤ (1+f)*(x^2-x)+f := by
  by_cases h : 1/3 ≤ f
  · nlinarith [mul_nonneg (show 0 ≤ 1+f by positivity) (sq_nonneg (2*x-1))]
  · have hprod : 0 ≤ (1+f)*(f-x)*(1-f-x) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxf)) (by linarith)
    nlinarith [hprod, pow_nonneg hf.le 3]

theorem crossingLarge (f x : ℝ) (hf : 0 < f) (hfx : f ≤ x) :
    0 ≤ (1+f)*x-f := by
  nlinarith [mul_nonneg hf.le (le_trans hf.le hfx)]

def quintic (g : ℚ) : ℚ :=
  1108661*g^5 - 2997360*g^4 + 3013125*g^3 - 1398750*g^2 + 302500*g - 25000

theorem quinticBracket :
    0 < quintic (80476256/100000000) ∧ quintic (80476258/100000000) < 0 := by
  norm_num [quintic]

#print axioms thresholdGap
#print axioms randomTwoMean
#print axioms randomTwoBounds
#print axioms randomTwoStrict
#print axioms freeCancellation
#print axioms unitCost
#print axioms radicalRange
#print axioms threeStrict
#print axioms stationary
#print axioms denPositive
#print axioms threeSquare
#print axioms threeMinimum
#print axioms threeAttains
#print axioms threeEdge
#print axioms crossingSmall
#print axioms crossingLarge
#print axioms quinticBracket

end DeterministicBuybackProphet
