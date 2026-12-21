import FormalConjectures.ErdosProblems.«672»

/-!
# Comparing the two formulations of Erdős problem 672

The statement in Formal Conjectures asks whether a counterexample exists.
The indexed statement used by dawncx0825 in JSP-000546 rules out every
such counterexample. We prove that these statements are exact negations.

Only the *type* of the Formal Conjectures question is used.
-/

namespace Erdos672Comparison

open Finset Erdos672

/-- The arithmetic progression indexed by `range k` has no repetitions when `d > 0`. -/
private theorem progression_injective {a d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : ℕ ↦ a + i * d) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)

/-- The range-product and finite-set statements agree for each length and exponent. -/
theorem fixed_parameters (k l : ℕ) :
    Erdos672With k l ↔
      ∀ {a d : ℕ}, 0 < a → 0 < d → Nat.gcd a d = 1 →
        ∀ y : ℕ, ∏ i ∈ range k, (a + i * d) ≠ y ^ l := by
  constructor
  · intro h a d ha hd hc y
    have hi := progression_injective (a := a) hd
    let s := (range k).image (fun i ↦ a + i * d)
    have hcard : s.card = k := (card_image_of_injective _ hi).trans (card_range k)
    have hap : Set.IsAPOfLengthWith s k a d := by
      constructor
      · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
      · ext x
        simp [s]
    have hprod := h s hcard a ha d hd hc hap y
    unfold s at hprod
    rw [prod_image hi.injOn] at hprod
    exact hprod
  · intro h s _ a ha d hd hc hap y
    have hs : s = (range k).image (fun i ↦ a + i * d) := by
      ext x
      change x ∈ (s : Set ℕ) ↔ _
      rw [hap.2]
      simp
    rw [hs, prod_image (progression_injective (a := a) hd).injOn]
    exact h ha hd hc y

/-- A negative answer to the imported question is equivalent to the indexed theorem. -/
theorem negative_answer_iff :
    (¬ (type_of% Erdos672.erdos_672)) ↔
      ∀ {a d k l : ℕ}, 0 < a → 0 < d → Nat.gcd a d = 1 → 4 ≤ k → 2 ≤ l →
        ∀ y : ℕ, ∏ i ∈ range k, (a + i * d) ≠ y ^ l := by
  constructor
  · intro h a d k l ha hd hc hk hl y
    have hh : Erdos672With k l := by
      by_contra hn
      exact h ⟨k, hk, l, hl, hn⟩
    exact (fixed_parameters k l).mp hh ha hd hc y
  · rintro h ⟨k, hk, l, hl, hn⟩
    apply hn
    exact (fixed_parameters k l).mpr fun ha hd hc y ↦ h ha hd hc hk hl y

#print axioms fixed_parameters
#print axioms negative_answer_iff

end Erdos672Comparison
