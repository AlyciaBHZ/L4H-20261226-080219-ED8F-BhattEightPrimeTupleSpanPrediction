import Target
import Mathlib
namespace Bhatt
def offsets : List ℕ := [0,2,6,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,
  102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188]

lemma admissible (p : ℕ) (hp : p.Prime) : ∃ r < p, ∀ x ∈ offsets, x%p ≠ r := by
  by_cases a : 41 < p
  · by_contra! h
    have sub : Finset.range p ⊆ offsets.toFinset.image (· % p) := by
      intro r hr
      obtain ⟨x,g,e⟩ := h r (Finset.mem_range.mp hr)
      exact Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr g,e⟩
    have t := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range,show offsets.toFinset.card = 41 by decide +kernel] at t
    omega
  have check : ∀ q : Fin 42, q.val.Prime → ∃ r : Fin q.val, ∀ x ∈ offsets, x%q.val ≠ r.val := by
    decide +kernel
  obtain ⟨r,h⟩ := check ⟨p,by omega⟩ hp
  exact ⟨r,r.isLt,h⟩

lemma close (v : ℕ) (h : v < 188) : ∃ x ∈ offsets, v < x ∧ x ≤ v+8 := by
  have t : ∀ i : Fin 188, ∃ x ∈ offsets, i.val < x ∧ x ≤ i.val+8 := by decide +kernel
  exact t ⟨v,h⟩
end Bhatt
