import OMAStatements.S_oeis_a386539
import Mathlib.Tactic.NormNum

/-!
Counterexample to Felix Huber's axis-aligned ellipse conjecture. The center moves
from the origin to (1/2, 1/4), increasing achievable area from 28 to 30.
The origin value is evaluated over every lattice point in the bounding box.
Credit: @jatin6
-/

namespace OMA.S_oeis_a386539.Certificate
open OMA.S_oeis_a386539

def vertices : List Point := [(-3,-1), (-2,-2), (3,-2), (4,-1), (4,1), (2,3), (-1,3), (-3,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem centered_area : area2 (centered 4 3) = 56 := by decide

theorem shifted_area : area2 vertices = 60 := by decide

end OMA.S_oeis_a386539.Certificate

open OMA.S_oeis_a386539 OMA.S_oeis_a386539.Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386539.main) := by
  intro h
  have hbound := h 4 3 (by decide) (by decide) (1/2) (1/4) vertices (by
    intro p hp
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num)
  rw [centered_area, shifted_area] at hbound
  exact (by decide : ¬ ((60:ℤ) ≤ 56)) hbound
