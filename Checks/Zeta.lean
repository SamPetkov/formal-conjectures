module

public import FormalConjectures.ErdosProblems.«625»

/-!
# Comparing the two formulations of Erdős 625

The December 2026 proof uses Lean 4.31.0. This file checks its statement against the
proposed Formal Conjectures variant under Lean 4.34.1. The proof of the limit itself
is in the earlier development. Only the type of the proposed variant is used here.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

noncomputable section
namespace Erdos625Comparison
universe u

/-- Literal definition from `PaperCheck.zeta` in `PaperTheorem.lean`. -/
def zeta {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ c : Fin n → Fin k, ∀ j, H.IsClique {v | c v = j} ∨ H.IsIndepSet {v | c v = j}}

private theorem induce_bot_iff {V : Type*} (H : SimpleGraph V) (s : Set V) :
    H.induce s = ⊥ ↔ H.IsIndepSet s := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  constructor
  · intro h x hx y hy _
    exact h ⟨x, hx⟩ ⟨y, hy⟩
  · intro h x y hxy
    exact h x.property y.property (fun e ↦ hxy.ne (Subtype.ext e)) hxy

/-- The two formulations admit exactly the same colourings for every number of colours. -/
theorem cocolorable_iff {V : Type*} (H : SimpleGraph V) (k : ℕ) :
    H.Cocolorable k ↔
      ∃ c : V → Fin k, ∀ j, H.IsClique {v | c v = j} ∨ H.IsIndepSet {v | c v = j} := by
  unfold SimpleGraph.Cocolorable
  refine exists_congr fun c ↦ forall_congr' fun j ↦ ?_
  rw [induce_bot_iff, SimpleGraph.induce_eq_top, or_comm]

/-- The identity colouring witnesses finiteness, including when `n = 0`. -/
theorem cochromaticNumber_eq {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.cochromaticNumber = (zeta H : ℕ∞) := by
  have hs : Set.ofPred H.Cocolorable = {k : ℕ | ∃ c : Fin n → Fin k,
      ∀ j, H.IsClique {v | c v = j} ∨ H.IsIndepSet {v | c v = j}} :=
    Set.ext (cocolorable_iff H)
  have hn : (Set.ofPred H.Cocolorable).Nonempty :=
    ⟨n, (cocolorable_iff H n).mpr ⟨id, fun j ↦ Or.inl (H.isClique_singleton j)⟩⟩
  rw [SimpleGraph.cochromaticNumber, zeta, ← hs, ENat.natCast_sInf hn]

theorem toNat_cochromaticNumber {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.cochromaticNumber.toNat = zeta H := by
  rw [cochromaticNumber_eq, ENat.toNat_natCast]

/-- Compare the full variant to the statement of `PaperCheck.abstract_result`.
Both the almost sure and moment conclusions use the same coupling. -/
theorem asymptotic_iff :
    type_of% @Erdos625.erdos_625.variants.asymptotic.{u} ↔
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)),
    (∀ n, 2 ≤ n → Measure.map (G n) P =
      SimpleGraph.binomialRandom (Fin n) ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩) →
    let Y : ℕ → Ω → ℝ := fun n w => (Real.logb 2 (n : ℝ))^3 / (n : ℝ) *
      (((G n w).chromaticNumber.toNat : ℝ) - (zeta (G n w) : ℝ))
    (∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (𝓝 (1 / 4 : ℝ))) ∧
    ∀ p : ℝ, 1 ≤ p →
      (∀ n ≥ 2, Integrable (fun w => |Y n w - 1 / 4| ^ p) P) ∧
      Tendsto (fun n => ∫ w, |Y n w - 1 / 4| ^ p ∂P) atTop (𝓝 0) := by
  simp only [toNat_cochromaticNumber]

#print axioms cochromaticNumber_eq
#print axioms toNat_cochromaticNumber
#print axioms asymptotic_iff

end Erdos625Comparison
