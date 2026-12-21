import Comparison
import JSP546.Erdos672

/-!
# Apply dawncx0825's result to the question in Formal Conjectures

No assertion from the problem file is used as a proof. The type of its
question fixes the target and the indexed theorem supplies the answer.
-/

theorem Erdos672Comparison.negative_answer : ¬ (type_of% Erdos672.erdos_672) := by
  apply Erdos672Comparison.negative_answer_iff.mpr
  intro a d k l ha hd hc hk hl y
  exact JSP546.erdos_672 ha hd hc hk hl y

#print axioms Erdos672Comparison.negative_answer
