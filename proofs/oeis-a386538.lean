import OMAStatements.S_oeis_a386538
import Mathlib.Tactic.NormNum

/-!
Counterexample to Felix Huber's circle conjecture. The center moves
from the origin to (1/2, 1/4), increasing achievable area from 138 to 140.
The origin value is evaluated over every lattice point in the bounding box.
Credit: @jatin6
-/

namespace OMA.S_oeis_a386538.Certificate
open OMA.S_oeis_a386538

def vertices : List Point := [(-6,-2), (-5,-4), (-4,-5), (-2,-6), (3,-6), (5,-5), (6,-4), (7,-2), (7,2), (6,4), (4,6), (2,7), (-1,7), (-3,6), (-5,4), (-6,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem centered_area : area2 (centered 7) = 276 := by decide

theorem shifted_area : area2 vertices = 280 := by decide

end OMA.S_oeis_a386538.Certificate

open OMA.S_oeis_a386538 OMA.S_oeis_a386538.Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386538.main) := by
  intro h
  have hbound := h 7 (1/2) (1/4) vertices (by
    intro p hp
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num)
  rw [centered_area, shifted_area] at hbound
  exact (by decide : ¬ ((280:ℤ) ≤ 276)) hbound
