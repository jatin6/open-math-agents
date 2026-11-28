import OMAStatements.S_oeis_a379600
import Mathlib.Tactic.NormNum

/-!
A counterexample to Felix Huber's nesting conjecture at the transition
from term 94 to term 95. The vertices below arise by a rotation with cosine
9999/10001 and sine 200/10001, followed by a translation.
All three strict half-plane tests are rational calculations.
Credit: @jatin6
-/

open OMA.S_oeis_a379600

namespace OMA.S_oeis_a379600.Certificate

def inner : Triangle := ⟨5445, 6308, 8333⟩
def nextTerm : Triangle := ⟨5568, 6545, 8593⟩
def enclosing : Triangle := ⟨5676, 6307, 8485⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem sequence_terms :
    ((prefixThrough 10353)[93]?, (prefixThrough 10353)[94]?) =
    (some inner, some nextTerm) := by decide +kernel

theorem fits : strictlyFits inner enclosing := by
  refine ⟨(1262600/10001, 1000/10001),
    (55707155/10001, 1090000/10001),
    (1000/10001, 63074692/10001), ?_⟩
  norm_num [inside, sqDist, inner, enclosing]

end OMA.S_oeis_a379600.Certificate

open OMA.S_oeis_a379600.Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379600.main) := by
  intro h
  exact h 10353 93 inner nextTerm enclosing
    (congrArg Prod.fst sequence_terms) (congrArg Prod.snd sequence_terms)
    (by unfold primitive enclosing; decide) (by decide) fits
