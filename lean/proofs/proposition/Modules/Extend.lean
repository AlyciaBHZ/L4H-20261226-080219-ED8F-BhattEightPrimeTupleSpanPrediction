import Target
import Mathlib
namespace Bhatt
def boundary (j : ℕ) := bhattPrime j + 8 < bhattPrime (j+1)
lemma mono : StrictMono bhattPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma prime (n : ℕ) : (bhattPrime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

lemma findGap (i : ℕ) : ∃ j, i ≤ j ∧ boundary j := by
  classical
  let m := (bhattPrime i + 10).factorial
  have d : bhattPrime i + 10 ≤ m := Nat.self_le_factorial _
  have ex : ∃ j, m + 10 < bhattPrime j := ⟨m+11,lt_of_lt_of_le (by omega : m+10 < m+11) (mono.id_le _)⟩
  obtain ⟨j,h⟩ := ex
  have hx : ∃ k, m+10 < bhattPrime k := ⟨j,h⟩
  let k := Nat.find hx
  have e : m + 10 < bhattPrime k := Nat.find_spec hx
  have l : i < k := mono.lt_iff_lt.mp (by omega)
  have u : bhattPrime (k-1) ≤ m+10 := not_lt.mp (Nat.find_min hx (show k-1 < k by omega))
  have v : bhattPrime (k-1) ≤ m+1 := by
    by_contra! b
    let t := bhattPrime (k-1)-m
    have f : 2 ≤ t := by unfold t;omega
    have z : t ∣ m := Nat.dvd_factorial (by omega) (by unfold t;omega)
    have w : t ∣ bhattPrime (k-1) := by
      rw [show bhattPrime (k-1) = m+t by unfold t;omega]
      exact dvd_add z (dvd_refl _)
    rcases (Nat.dvd_prime (prime (k-1))).mp w with c|c <;> unfold t at * <;> omega
  refine ⟨k-1,by omega,?_⟩
  unfold boundary
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  omega

theorem extend (i j : ℕ) (a : ∃ w < i, boundary w)
    (ij : i ≤ j) (width : 188 ≤ bhattPrime j - bhattPrime i)
    (h : ∀ v, i ≤ v → v < j → ¬boundary v) :
    ∃ l n : ℕ, 0 < l ∧ bhattCluster 8 l n ∧ 188 ≤ bhattSpan l n := by
  classical
  let S := (Finset.range i).filter boundary
  have ne : S.Nonempty := by
    obtain ⟨j,b,c⟩ := a
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,c⟩⟩
  let l := S.max' ne
  have le := Finset.mem_filter.mp (S.max'_mem ne)
  have li : l < i := Finset.mem_range.mp le.1
  have ex := findGap j
  let r := Nat.find ex
  have b : j ≤ r ∧ boundary r := Nat.find_spec ex
  have t := b.1
  refine ⟨l+1,r-l,by omega,⟨by omega,Or.inr ?_,?_,?_⟩,?_⟩
  · simpa [boundary] using show boundary l from le.2
  · intro z hj
    by_contra! bad
    have q : boundary (l+1+z) := bad
    by_cases e : l+1+z < i
    · have u : l+1+z ≤ l := S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,q⟩)
      omega
    · by_cases f : l+1+z < j
      · exact h _ (by omega) f q
      exact Nat.find_min ex (show l+1+z < r by omega) ⟨by omega,q⟩
  · rw [show l+1+(r-l)=r+1 by omega,Nat.add_sub_cancel]
    exact b.2
  · unfold bhattSpan
    rw [show l+1+(r-l)-1 = r by omega]
    have := mono.monotone (show l+1 ≤ i by omega)
    have := mono.monotone t
    omega
end Bhatt
