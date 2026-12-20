module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Odd Pascal rows with a prescribed periodic weight

Extends the periodic Pascal modules on Ranbaixin's public A397501 branch.
The reflected bound drops all patterns with no fully selected reflection orbit
after normalization to a ratio greater than one half.
The underlying OEIS conjecture about unrestricted subsets remains outside this work.
Ranbaixin maintains the project. OpenAI Codex carried out the formalization.
-/
@[expose] public section

namespace A397501Periodic

open Finset

variable {q : ℕ} [NeZero q]

/-- Weight of the indices selected by a mask of residue classes in an odd row. -/
noncomputable def residueWeight (m : ℕ) (b : ZMod q → Bool) : ℝ :=
  ∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
    ((2 * m + 1).choose j : ℝ)

/-- Reflect around the middle of the row and discard all one-sided
selection patterns that cannot realize the larger complementary ratio. -/
theorem reflected_ratio_rows_card_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hh : ρ ≠ 1 / 2) :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool, residueWeight m b = ρ * 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1) * ((q + 1) / 2 - 1) := by
  sorry

/-- Quantitative version of the fixed-period exclusion for quarter-weight blocks. -/
theorem reflected_quarter_rows_card_le :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool,
        (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
          4 * (2 * m + 1).choose j) = 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1) * ((q + 1) / 2 - 1) := by
  sorry

end A397501Periodic
