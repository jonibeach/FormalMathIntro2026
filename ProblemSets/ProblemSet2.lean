module

public import Mathlib.Tactic -- the import the students have practiced under

set_option linter.unusedTactic false

public section

namespace AaltoFormalMathProblems2026

section
/-!
# Problem set 2: Cauchy sequences and bounded sequences on `ℝ`
-/


/-
## Convergent sequences are necessarily Cauchy
-/

-- This is the same definition as in *Section02reals* of the Buzzard & Mehta exercises.
/-- If `n ↦ a(n)` is a sequence of reals and `t` is a real, `TendsTo a t`
is the assertion that the limit of `a(n)` as `n → ∞` is `t`. -/
def TendsTo (a : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ B : ℕ, ∀ n, B ≤ n → |a n - t| < ε

lemma tendsTo_def {a : ℕ → ℝ} {t : ℝ} :
    TendsTo a t ↔ ∀ ε, 0 < ε → ∃ B : ℕ, ∀ n, B ≤ n → |a n - t| < ε := by
  rfl -- true by definition

/-- If `n ↦ a(n)` is a sequence of reals, `IsCauchy a` is the assertion that
`n ↦ a(n)` is a Cauchy sequence (just as in MS-C1541 Metric Spaces). -/
def IsCauchy (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ B, ∀ n m, B ≤ n → B ≤ m → |a n - a m| < ε

lemma isCauchy_def {a : ℕ → ℝ} :
    IsCauchy a ↔ ∀ ε > 0, ∃ B : ℕ, ∀ n m, B ≤ n → B ≤ m → |a n - a m| < ε := by
  rfl -- true by definition

-- EXERCISE 1
/-- Any convergent real-number sequence is necessarily a Cauchy sequence. -/
theorem isCauchy_of_tendsTo {a : ℕ → ℝ} {t : ℝ} (a_lim : TendsTo a t) :
    IsCauchy a := by
      intro ε hε
      have hε2 := div_pos hε two_pos

      obtain ⟨B, hB⟩ := a_lim (ε/2) hε2
      use B

      intro n m hn hm
      have hn := hB n hn
      have hm := hB m hm

      have hsum := add_lt_add hn hm

      have hsum': |a n - a m| ≤ |a n - t| + |a m - t| := by
        rw [abs_sub_comm (a m) t]
        exact abs_sub_le (a n) t (a m)

      have := lt_of_le_of_lt hsum' hsum
      linarith

/-
## Cauchy sequences are necessarily bounded
-/

/-- If `n ↦ a(n)` is a sequence of reals, `IsBounded a` is the assertion that
`n ↦ a(n)` is a bounded sequence (just as in MS-C1541 Metric Spaces). -/
def IsBounded (a : ℕ → ℝ) :=
  ∃ M, ∀ n, |a n| ≤ M

-- EXERCISE 2
-- Before we can prove that all Cauchy-sequences are bounded, we need an auxiliary result.
lemma exists_forall_abs_initial_le (a : ℕ → ℝ) (m : ℕ) :
    ∃ M, ∀ n < m, |a n| ≤ M := by
  induction m with
  | zero =>
    simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, exists_const]
  | succ m ih_m =>
    obtain ⟨M, hM⟩  := ih_m
    let b := max M |a m|
    use b

    intro n hn
    have n_eq_or_lt : n < m ∨ n = m := by omega

    rcases n_eq_or_lt with h | h
    .
      exact le_sup_of_le_left (hM n h)
    .
      simp only [h]
      exact Std.right_le_max

-- EXERCISE 3
/-- Any Cauchy sequence is bounded. -/
theorem isBounded_of_isCauchy {a : ℕ → ℝ} (a_cauchy : IsCauchy a) :
    IsBounded a := by
      obtain ⟨M, hM⟩ := a_cauchy 1 one_pos
      unfold IsBounded

      obtain ⟨B, hB⟩ := exists_forall_abs_initial_le a M

      use max B (1 + |a M|)
      intro n


      rcases lt_or_ge n M with h | h
      .
        exact le_sup_of_le_left (hB n h)
      .


        have h':  ∀ (n : ℕ), M ≤ n → |a n| < 1 + |a M| := by
          intro n' hn'
          have h := fun n hn => hM n M hn le_rfl
          have s := h n' hn'

          linarith [abs_sub_abs_le_abs_sub (a n') (a M)]

        simp only [le_max_iff]
        right
        linarith [h' n h]

-- EXERCISE 4
-- Now we easily get that:
/-- Any convergent real-number sequence is bounded. -/
theorem isBounded_of_tendsTo {a : ℕ → ℝ} {t : ℝ} (a_lim : TendsTo a t) :
    IsBounded a := by
      exact isBounded_of_isCauchy (isCauchy_of_tendsTo a_lim)

end

end AaltoFormalMathProblems2026

end
