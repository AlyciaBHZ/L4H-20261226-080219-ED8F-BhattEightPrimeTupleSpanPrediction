import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Nth

noncomputable def bhattPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def bhattCluster (d i n : ℕ) : Prop :=
  0 < n ∧
  (i = 0 ∨ bhattPrime (i - 1) + d < bhattPrime i) ∧
  (∀ j : ℕ, j + 1 < n → bhattPrime (i + j + 1) ≤ bhattPrime (i + j) + d) ∧
  bhattPrime (i + n - 1) + d < bhattPrime (i + n)

noncomputable def bhattSpan (i n : ℕ) : ℕ :=
  bhattPrime (i + n - 1) - bhattPrime i

def bhattTuples : Prop :=
  ∀ s : List ℕ, (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ s, x % p ≠ r) →
    ∀ b : ℕ, ∃ t : ℕ, b ≤ t ∧ ∀ x ∈ s, (t + x).Prime

def wishpool_target_prop : Prop :=
  bhattTuples → ∃ i n : ℕ, 0 < i ∧ bhattCluster 8 i n ∧ 188 ≤ bhattSpan i n
