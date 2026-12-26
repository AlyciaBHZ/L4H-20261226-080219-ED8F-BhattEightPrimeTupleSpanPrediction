import Target
import Extend
import Pattern
open Bhatt
theorem wishpool_solution : wishpool_target_prop := by
  intro ht
  obtain ⟨w,_,c⟩ := findGap 0
  obtain ⟨t,l,h⟩ := ht offsets admissible (bhattPrime w+1)
  let i := Nat.count Nat.Prime t
  let j := Nat.count Nat.Prime (t+188)
  have a : bhattPrime i = t := Nat.nth_count (by simpa using h 0 (by decide))
  have b : bhattPrime j = t+188 := Nat.nth_count (h 188 (by decide))
  have u : w < i := mono.lt_iff_lt.mp (by omega)
  have v : i ≤ j := mono.le_iff_le.mp (by omega)
  apply Bhatt.extend i j ⟨w,u,c⟩ v (by omega)
  intro k e g
  have m := mono.monotone e
  have n := mono g
  obtain ⟨x,d,r,s⟩ := Bhatt.close (bhattPrime k-t) (by omega)
  let z := Nat.count Nat.Prime (t+x)
  have p : bhattPrime z = t+x := Nat.nth_count (h x d)
  have q : k < z := mono.lt_iff_lt.mp (by omega)
  have := mono.monotone (show k+1 ≤ z by omega)
  unfold boundary
  omega
