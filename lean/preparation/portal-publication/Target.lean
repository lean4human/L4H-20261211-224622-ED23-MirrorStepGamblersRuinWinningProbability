import Mathlib

def wishpool_target_prop : Prop :=
  let Formula := ℝ → ℝ → ℝ → ℕ → ℕ → ℝ
  let combine (op : ℝ → ℝ → ℝ) (f g : Formula) : Formula :=
    fun q₁ q₂ p N x => op (f q₁ q₂ p N x) (g q₁ q₂ p N x)
  let squareRoot (f : Formula) : Formula :=
    fun q₁ q₂ p N x => Real.sqrt (f q₁ q₂ p N x)
  let power (exponent : ℕ → ℕ → ℕ) (f : Formula) : Formula :=
    fun q₁ q₂ p N x => f q₁ q₂ p N x ^ exponent N x
  let ifZero (test whenZero whenNonzero : Formula) : Formula :=
    fun q₁ q₂ p N x =>
      @ite ℝ (test q₁ q₂ p N x = 0) (Classical.propDecidable _)
        (whenZero q₁ q₂ p N x) (whenNonzero q₁ q₂ p N x)
  let closed (C : Set Formula) : Prop :=
    (∀ r : ℚ, ((fun _ _ _ _ _ => (r : ℝ)) : Formula) ∈ C) ∧
    ((fun q₁ _ _ _ _ => q₁) : Formula) ∈ C ∧
    ((fun _ q₂ _ _ _ => q₂) : Formula) ∈ C ∧
    ((fun _ _ p _ _ => p) : Formula) ∈ C ∧
    ((fun _ _ _ N _ => (N : ℝ)) : Formula) ∈ C ∧
    ((fun _ _ _ _ x => (x : ℝ)) : Formula) ∈ C ∧
    (∀ f g : Formula, f ∈ C → g ∈ C →
      combine (· + ·) f g ∈ C ∧
      combine (· - ·) f g ∈ C ∧
      combine (· * ·) f g ∈ C ∧
      combine (· / ·) f g ∈ C) ∧
    (∀ f : Formula, f ∈ C →
      squareRoot f ∈ C ∧
      power (fun N _ => N) f ∈ C ∧
      power (fun _ x => x) f ∈ C ∧
      power (fun N x => N - x) f ∈ C) ∧
    (∀ test whenZero whenNonzero : Formula,
      test ∈ C → whenZero ∈ C → whenNonzero ∈ C →
      ifZero test whenZero whenNonzero ∈ C)
  ∃ F : Formula, (∀ C : Set Formula, closed C → F ∈ C) ∧
    ∀ (N : ℕ) (q₁ q₂ p : ℝ),
      2 ≤ N → 0 ≤ q₁ → 0 ≤ q₂ → 0 < p → p < 1 → q₁ + q₂ + p = 1 →
      let f : ℕ → ℝ := F q₁ q₂ p N
      f 0 = 0 ∧ f N = 1 ∧
        ∀ x : ℕ, 0 < x → x < N →
          f x = q₁ * f (x - 1) + q₂ * f (x + 1) + p * f (N - x)
