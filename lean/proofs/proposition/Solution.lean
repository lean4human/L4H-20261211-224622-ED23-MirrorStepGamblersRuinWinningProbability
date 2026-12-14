import Target
import Mathlib

private noncomputable def mirrorParameter (a b : ℝ) : ℝ :=
  (a + b) / (a * b) - 2

private noncomputable def mirrorRoot (a b : ℝ) : ℝ :=
  (mirrorParameter a b + Real.sqrt (mirrorParameter a b * mirrorParameter a b - 4)) / 2

private noncomputable def mirrorCoefficient (a b : ℝ) : ℝ :=
  1 - a / mirrorRoot a b - b * mirrorRoot a b

private noncomputable def mirrorProfile (a b p : ℝ) (N x : ℕ) : ℝ :=
  let z := mirrorRoot a b
  let v := mirrorCoefficient a b
  (p * (z ^ x - 1) + v * (z ^ (N - x) - z ^ N)) / ((v - p) * (1 - z ^ N))

private noncomputable def mirrorFormula (a b p : ℝ) (N x : ℕ) : ℝ :=
  @ite ℝ (a = 0) (Classical.propDecidable _)
    (@ite ℝ ((x : ℝ) = 0) (Classical.propDecidable _) 0 1)
    (@ite ℝ (b = 0) (Classical.propDecidable _)
      (@ite ℝ ((N : ℝ) - (x : ℝ) = 0) (Classical.propDecidable _) 1 0)
      (mirrorProfile a b p N x))

private theorem mirrorRoot_spec {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b < 1) :
    1 < mirrorRoot a b ∧
      mirrorRoot a b + (mirrorRoot a b)⁻¹ = mirrorParameter a b := by
  let t := mirrorParameter a b
  let z := mirrorRoot a b
  have hab : 0 < a * b := mul_pos ha hb
  have hbound : 4 * (a * b) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg (a - b)]
  have hs : 0 < a + b := add_pos ha hb
  have ht : 2 < t := by
    have hd : (a + b) * (a + b) < (a + b) * 1 := mul_lt_mul_of_pos_left h hs
    have hd' : 4 < (a + b) / (a * b) :=
      (lt_div_iff₀ hab).2 (by linarith)
    change 2 < (a + b) / (a * b) - 2
    linarith
  have hrad : 0 ≤ t * t - 4 := by nlinarith [sq_nonneg (t - 2)]
  have hsqrt := Real.sq_sqrt hrad
  have hnonneg := Real.sqrt_nonneg (t * t - 4)
  have hzdef : z = (t + Real.sqrt (t * t - 4)) / 2 := rfl
  have hz : 1 < z := by linarith
  have hpoly : z * z + 1 = t * z := by
    rw [hzdef]
    nlinarith only [hsqrt]
  have hzne : z ≠ 0 := by linarith
  refine ⟨hz, ?_⟩
  change z + z⁻¹ = t
  calc
    z + z⁻¹ = (z * z + 1) / z := by field_simp
    _ = t := (div_eq_iff hzne).2 hpoly

private theorem mirrorCoefficients {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (h : a + b + p = 1) :
    let z := mirrorRoot a b
    let v := mirrorCoefficient a b
    v * (1 - a * z - b / z) = p * p ∧ v ≠ p := by
  obtain ⟨hz, hs⟩ := mirrorRoot_spec ha hb (by linarith)
  let z := mirrorRoot a b
  let s := z + z⁻¹
  let v := mirrorCoefficient a b
  let u := 1 - a * z - b / z
  change v * u = p * p ∧ v ≠ p
  have hzne : z ≠ 0 := by change mirrorRoot a b ≠ 0; linarith
  have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hzne
  have hsz : s = (a + b) / (a * b) - 2 := hs
  have hab : (a * b) ≠ 0 := (mul_pos ha hb).ne'
  have he : (a * b) * (s + 2) = a + b := by
    rw [hsz, sub_add_cancel, mul_comm, div_mul_cancel₀ _ hab]
  have hv : v = 1 - a * z⁻¹ - b * z := by rfl
  have hu : u = 1 - a * z - b * z⁻¹ := by rfl
  have hprod : v * u = p * p := by
    calc
      v * u = 1 - (a + b) * s + (a - b)^2 + (a * b) * s^2 := by
        rw [hv, hu]
        dsimp only [s]
        linear_combination (a - b)^2 * hzi
      _ = p * p := by
        rw [show p = 1 - (a + b) by linarith]
        linear_combination (s - 2) * he
  refine ⟨hprod, ?_⟩
  intro hve
  have hue : u = p := by
    rw [hve] at hprod
    exact mul_left_cancel₀ hp.ne' hprod
  have hsum : v + u = 2 - (a + b) * s := by
    rw [hv, hu]
    dsimp only [s]
    ring
  have hsq : 4 * (a * b) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg (a - b)]
  have hr : 4 ≤ (a + b) * (s + 2) := by
    have hm : (a * b) * ((a + b) * (s + 2)) = (a + b) * (a + b) := by
      rw [← mul_left_comm (a + b), he]
    apply le_of_mul_le_mul_left (a := a * b) _ (mul_pos ha hb)
    linarith
  rw [hve, hue] at hsum
  nlinarith

private theorem mirrorProfile_spec {a b p : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h : a + b + p = 1) (hN : 2 ≤ N) :
    mirrorProfile a b p N 0 = 0 ∧ mirrorProfile a b p N N = 1 ∧
      ∀ x : ℕ, 0 < x → x < N →
        mirrorProfile a b p N x =
          a * mirrorProfile a b p N (x - 1) +
          b * mirrorProfile a b p N (x + 1) + p * mirrorProfile a b p N (N - x) := by
  obtain ⟨hprod, hvp⟩ := mirrorCoefficients ha hb hp h
  let z := mirrorRoot a b
  let v := mirrorCoefficient a b
  obtain ⟨hz, _⟩ := mirrorRoot_spec ha hb (by linarith)
  change 1 < z at hz
  have hzne : z ≠ 0 := by linarith
  have hNpow : 1 < z ^ N := one_lt_pow₀ hz (by omega)
  have hd : (v - p) * (1 - z ^ N) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hvp) (sub_ne_zero.mpr hNpow.ne)
  constructor
  · simp [mirrorProfile]
  constructor
  · change (p * (z ^ N - 1) + v * (z ^ (N - N) - z ^ N)) /
      ((v - p) * (1 - z ^ N)) = 1
    rw [Nat.sub_self, pow_zero, div_eq_iff hd]
    ring
  intro x hx hxN
  have prev : z ^ (x - 1) = z ^ x / z := by
    apply (eq_div_iff hzne).2
    rw [← pow_succ, show x - 1 + 1 = x by omega]
  have nextReverse : z ^ (N - (x + 1)) = z ^ (N - x) / z := by
    apply (eq_div_iff hzne).2
    rw [← pow_succ, show N - (x + 1) + 1 = N - x by omega]
  have prevReverse : z ^ (N - (x - 1)) = z ^ (N - x) * z := by
    rw [← pow_succ, show N - x + 1 = N - (x - 1) by omega]
  have hv : v = 1 - a / z - b * z := rfl
  change v * (1 - a * z - b / z) = p * p at hprod
  have hleft : p = a * (p / z) + b * (p * z) + p * v := by
    calc
      p = (a / z + b * z + v) * p := by rw [hv]; ring
      _ = _ := by ring
  have hright : v = a * (v * z) + b * (v / z) + p * p := by
    linear_combination hprod
  simp only [mirrorProfile, ← show z = mirrorRoot a b by rfl,
    ← show v = mirrorCoefficient a b by rfl]
  rw [prev, prevReverse, nextReverse, pow_succ, show N - (N - x) = x by omega]
  field_simp [hzne] at hleft hright
  rw [← mul_div_assoc a, ← mul_div_assoc b, ← mul_div_assoc p, ← add_div, ← add_div]
  congr 1
  field_simp [hzne]
  linear_combination (p * z ^ x) * hleft + (z ^ (N - x)) * hright + (z * (p + v * z ^ N)) * h

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  refine ⟨mirrorFormula, ?_, ?_⟩
  · intro C h
    rcases h with ⟨fixed, ha, hb, hp, hN, hx, arith, rootpow, branch⟩
    have zero : (fun (_ _ _ : ℝ) (_ _ : ℕ) => (0 : ℝ)) ∈ C := by
      simpa using fixed 0
    have one : (fun (_ _ _ : ℝ) (_ _ : ℕ) => (1 : ℝ)) ∈ C := by
      simpa using fixed 1
    have two : (fun (_ _ _ : ℝ) (_ _ : ℕ) => (2 : ℝ)) ∈ C := by
      simpa using fixed 2
    have four : (fun (_ _ _ : ℝ) (_ _ : ℕ) => (4 : ℝ)) ∈ C := by
      simpa using fixed 4
    have sum := (arith _ _ ha hb).1
    have prod := (arith _ _ ha hb).2.2.1
    have ratio := (arith _ _ sum prod).2.2.2
    have param := (arith _ _ ratio two).2.1
    have radicand :=
      (arith _ _ (arith _ _ param param).2.2.1 four).2.1
    have root := (arith _ _ (arith _ _ param (rootpow _ radicand).1).1 two).2.2.2
    have coef := (arith _ _ (arith _ _ one (arith _ _ ha root).2.2.2).2.1
      (arith _ _ hb root).2.2.1).2.1
    have powN := (rootpow _ root).2.1
    have powX := (rootpow _ root).2.2.1
    have powReverse := (rootpow _ root).2.2.2
    have numerator := (arith _ _
      (arith _ _ hp (arith _ _ powX one).2.1).2.2.1
      (arith _ _ coef (arith _ _ powReverse powN).2.1).2.2.1).1
    have denominator := (arith _ _
      (arith _ _ coef hp).2.1 (arith _ _ one powN).2.1).2.2.1
    exact branch _ _ _ ha (branch _ _ _ hx zero one)
      (branch _ _ _ hb (branch _ _ _ (arith _ _ hN hx).2.1 one zero)
        (arith _ _ numerator denominator).2.2.2)
  · intro N a b p hN ha hb hp hp₁ h
    classical
    by_cases az : a = 0
    · subst a
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      constructor
      · simp [mirrorFormula]
      constructor
      · simp [mirrorFormula, hn]
      intro x hx hxN
      have h1 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      have h2 : (x : ℝ) + 1 ≠ 0 := by positivity
      have h3 : ((N - x : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - x ≠ 0 by omega)
      simp [mirrorFormula, h1, h2, h3]
      linarith
    by_cases bz : b = 0
    · subst b
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      constructor
      · simp [mirrorFormula, az, hn]
      constructor
      · simp [mirrorFormula, az]
      intro x hx hxN
      have h1 : (N : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxN.ne')
      have h2 : (N : ℝ) - ((x - 1 : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (show N ≠ x - 1 by omega))
      have h3 : (N : ℝ) - ((N - x : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (show N ≠ N - x by omega))
      simp [mirrorFormula, az, h1, h2, h3]
    simpa [mirrorFormula, az, bz] using
      mirrorProfile_spec (lt_of_le_of_ne ha (Ne.symm az)) (lt_of_le_of_ne hb (Ne.symm bz)) hp h hN
