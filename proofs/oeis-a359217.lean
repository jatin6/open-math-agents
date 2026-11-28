import OMAStatements.S_oeis_a359217
import Mathlib.Tactic.Ring

/-!
Credit: @jatin6. We give the full corrected coordinate law in addition to
a counterexample. A horizontal step followed by a vertical step travels
along the edge of a diamond; one such pair crosses its starting seam.
-/

namespace OMA.S_oeis_a359217.Correction
open OMA.S_oeis_a359217

/-- The position after t pairs of steps on the ring of radius 2s. -/
def cornerPath (s t : ℤ) : Point :=
  (if t = 0 then 2*s-2 else if t ≤ 4*s then 2*s-t else t-6*s,
   if t ≤ 2*s then t else if t ≤ 6*s then 4*s-t else t-8*s)

set_option maxHeartbeats 2500000 in
private theorem pair_step (s t : ℤ) (hs : 1 ≤ s) (ht : 0 ≤ t) (hend : t < 8*s) :
    move (move (cornerPath s t)) = cornerPath s (t+1) := by
  simp only [cornerPath, move]
  split_ifs <;> first | rfl | apply Prod.ext <;> dsimp <;> omega

private theorem horizontal (s t : ℤ) : (move (cornerPath s t)).2 = (cornerPath s t).2 := by
  simp only [cornerPath, move]
  split_ifs <;> first | rfl | omega

private def start (r : ℕ) := 8*r*(r+1)

private theorem positions (r : ℕ) (hstart : walk (start r) = cornerPath (r+1) 0)
    (t : ℕ) (ht : t ≤ 8*(r+1)) :
    walk (start r + 2*t) = cornerPath (r+1) t := by
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
    rw [show start r + 2*(t+1) = (start r + 2*t) + 1 + 1 by omega, walk, walk,
        ih (by omega)]
    push_cast
    apply pair_step <;> omega

private theorem start_pos (r : ℕ) : walk (start r) = cornerPath (r+1) 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h := positions r ih (8*(r+1)) le_rfl
    rw [show start (r+1) = start r + 2*(8*(r+1)) by unfold start; ring, h]
    push_cast
    simp only [cornerPath]
    split_ifs <;> first | rfl | apply Prod.ext <;> dsimp <;> omega

/-- Every index in the ring, including the horizontal half of each pair.
The ranges [8r(r+1), 8(r+1)(r+2)) are consecutive and cover the walk. -/
theorem corrected_height (r j : ℕ) (hj : j < 16*(r+1)) :
    (walk (8*r*(r+1)+j)).2 = (cornerPath (r+1) (j/2 : ℕ)).2 := by
  have h := positions r (start_pos r) (j/2) (by omega)
  change (walk (start r+j)).2 = _
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he | ho
  · rw [show start r+j = start r+2*(j/2) by omega, h]
  · rw [show start r+j = (start r+2*(j/2))+1 by omega, walk, h, horizontal]

end OMA.S_oeis_a359217.Correction

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359217.main) := by
  intro h
  exact (by decide : (OMA.S_oeis_a359217.walk 6).2 ≠ OMA.S_oeis_a359217.claimed 6) (h 6)
