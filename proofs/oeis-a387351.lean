import OMAStatements.S_oeis_a387351
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! Credit: @jatin6. Reduce the difference of the two columns to a rotation
by the golden ratio. The three intervals below are its first-return domains. -/
namespace OMA.S_oeis_a387351.Returns
open OMA.S_oeis_a387351

private theorem bounds : 1.618 < phi ∧ phi < 1.619 := by
  unfold phi
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith only [h, h']

private theorem quadratic : phi^2 = phi+1 := by
  unfold phi
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- The fractional part of n*phi selects exactly one of three column differences. -/
private theorem classify (n z : ℤ) (a : (z:ℝ) ≤ n*phi) (b : (n:ℝ)*phi < z+1) :
    difference n = if (n:ℝ)*phi-z < (phi-1)/2 then 1
      else if (n:ℝ)*phi-z < phi/2 then 0 else -1 := by
  have low := bounds.1
  have high := bounds.2
  have angle := quadratic
  let x : ℝ := n*phi-z
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x < 1 := by dsimp [x]; linarith
  have h0 : ⌊(n:ℝ)*phi⌋ = z := Int.floor_eq_iff.mpr ⟨a,b⟩
  have p : 0 < 2-phi := by linarith
  have hprod : 0 ≤ (2-phi)*x := mul_nonneg p.le hx
  have hprod' := mul_lt_mul_of_pos_left hx' p
  have hmul : ((n:ℝ)+z)*phi = 2*z+n+(2-phi)*x := by
    dsimp [x]
    linear_combination (n:ℝ)*angle
  have boundary : (2-phi)*((phi-1)/2) = phi-3/2 := by nlinarith only [angle]
  unfold difference
  dsimp only
  rw [h0]
  change _ = if x < _ then _ else if x < _ then _ else _
  by_cases hc : x < phi/2
  · have hf : ⌊(n:ℝ)*(phi+1)-phi/2⌋ = n+z-1 := by
      apply Int.floor_eq_iff.mpr
      dsimp [x] at hc hx
      push_cast
      constructor <;> linarith
    rw [hf]
    by_cases hl : x < (phi-1)/2
    · have hr := mul_lt_mul_of_pos_left hl p
      rw [boundary] at hr
      have hf2 : ⌊((n+z-1:ℤ):ℝ)*phi+1/2⌋ = 2*z+n-2 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> nlinarith only [hmul, hprod, hr, low, high]
      rw [hf2, if_pos hl]; omega
    · have hr := mul_le_mul_of_nonneg_left (le_of_not_gt hl) p.le
      rw [boundary] at hr
      have hf2 : ⌊((n+z-1:ℤ):ℝ)*phi+1/2⌋ = 2*z+n-1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> nlinarith only [hmul, hprod', hr, low, high]
      rw [hf2, if_neg hl, if_pos hc]; omega
  · have hf : ⌊(n:ℝ)*(phi+1)-phi/2⌋ = n+z := by
      apply Int.floor_eq_iff.mpr
      dsimp [x] at hc hx'
      push_cast
      constructor <;> linarith
    have hf2 : ⌊((n+z:ℤ):ℝ)*phi+1/2⌋ = 2*z+n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith only [hmul, hprod, hprod', low, high]
    have hl : ¬ x < (phi-1)/2 := by linarith
    rw [hf, hf2, if_neg hl, if_neg hc]; omega

private noncomputable abbrev lo : ℝ := phi/2
private noncomputable abbrev hi : ℝ := 1

private theorem band (n z : ℤ) (h : (z:ℝ) ≤ n*phi) (h' : (n:ℝ)*phi < z+1) :
    hit n ↔ lo+z ≤ n*phi ∧ (n:ℝ)*phi < hi+z := by
  unfold hit
  rw [classify n z h h']
  dsimp [lo, hi]
  split_ifs <;> constructor <;> intro H <;> first | norm_num at H ⊢ | skip
  all_goals first | contradiction | assumption | omega | (constructor <;> linarith [bounds.1,bounds.2]) | linarith [bounds.1,bounds.2]

private theorem inside (n z : ℤ) (a : lo+z ≤ n*phi) (b : (n:ℝ)*phi < hi+z) : hit n :=
  (band n z (by dsimp [lo] at a; linarith [bounds.1])
    (by dsimp [hi] at b; linarith [bounds.2])).mpr ⟨a,b⟩

private theorem outside (n z : ℤ) (a : hi+z ≤ n*phi) (b : (n:ℝ)*phi < lo+z+1) : ¬ hit n := by
  let k := ⌊(n:ℝ)*phi⌋
  intro H
  obtain ⟨u,v⟩ := (band n k (Int.floor_le _) (Int.lt_floor_add_one _)).mp H
  by_cases hk : k ≤ z
  · have t : (k:ℝ) ≤ z := by exact_mod_cast hk
    linarith
  · have t : (z:ℝ)+1 ≤ k := by exact_mod_cast (show z+1 ≤ k by omega)
    linarith

private theorem sector0 (n z : ℤ)
    (a : lo ≤ (n:ℝ)*phi-z) (b : (n:ℝ)*phi-z < 9-5*phi) : firstGap n 5 := by
  refine ⟨inside n z
    (by simp only [lo] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2])
    (by simp only [lo,hi] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2]), by decide, ?_, ?_⟩
  · apply inside (n+5) (z+8) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
  · intro e hp he
    interval_cases e
    · apply outside (n+1) (z+1) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+2) (z+3) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+3) (z+4) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+4) (z+6) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])

private theorem sector1 (n z : ℤ)
    (a : 9-5*phi ≤ (n:ℝ)*phi-z) (b : (n:ℝ)*phi-z < lo+5-3*phi) : firstGap n 8 := by
  refine ⟨inside n z
    (by simp only [lo] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2])
    (by simp only [lo,hi] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2]), by decide, ?_, ?_⟩
  · apply inside (n+8) (z+13) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
  · intro e hp he
    interval_cases e
    · apply outside (n+1) (z+1) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+2) (z+3) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+3) (z+4) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+4) (z+6) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+5) (z+8) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+6) (z+9) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+7) (z+11) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])

private theorem sector2 (n z : ℤ)
    (a : lo+5-3*phi ≤ (n:ℝ)*phi-z) (b : (n:ℝ)*phi-z < hi) : firstGap n 3 := by
  refine ⟨inside n z
    (by simp only [lo,hi] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2])
    (by simp only [lo,hi] at a b ⊢; nlinarith only [a,b,bounds.1,bounds.2]), by decide, ?_, ?_⟩
  · apply inside (n+3) (z+5) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
  · intro e hp he
    interval_cases e
    · apply outside (n+1) (z+1) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])
    · apply outside (n+2) (z+3) <;> (simp only [lo,hi] at a b ⊢; push_cast; nlinarith only [a,b,bounds.1,bounds.2])

private theorem unique_gap {n d e : ℤ} (a : firstGap n d) (b : firstGap n e) : d=e := by
  rcases lt_trichotomy d e with h | h | h
  · exact False.elim (b.2.2.2 d a.2.1 h a.2.2.1)
  · exact h
  · exact False.elim (a.2.2.2 e b.2.1 h b.2.2.1)

theorem gap_values : gaps = ({5, 8, 3} : Set ℤ) := by
  ext d
  change (∃ n : ℤ, 1 ≤ n ∧ firstGap n d) ↔ _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, _, g⟩
    let z := ⌊(n:ℝ)*phi⌋
    obtain ⟨a,b⟩ := (band n z (Int.floor_le _) (Int.lt_floor_add_one _)).mp g.1
    by_cases h : (n:ℝ)*phi-z < 9-5*phi
    · exact Or.inl (unique_gap g (sector0 n z (by linarith) h))
    · by_cases h' : (n:ℝ)*phi-z < lo+5-3*phi
      · exact Or.inr (Or.inl (unique_gap g (sector1 n z (le_of_not_gt h) h')))
      · exact Or.inr (Or.inr (unique_gap g (sector2 n z (le_of_not_gt h') (by linarith))))
  · rintro (rfl | rfl | rfl)
    · refine ⟨3, by decide, sector0 3 4 ?_ ?_⟩ <;> norm_num [lo,hi] <;> linarith [bounds.1,bounds.2]
    · refine ⟨8, by decide, sector1 8 12 ?_ ?_⟩ <;> norm_num [lo,hi] <;> linarith [bounds.1,bounds.2]
    · refine ⟨21, by decide, sector2 21 33 ?_ ?_⟩ <;> norm_num [lo,hi] <;> linarith [bounds.1,bounds.2]

end OMA.S_oeis_a387351.Returns

theorem OMA.solution : type_of% @OMA.S_oeis_a387351.main := by
  rw [OMA.S_oeis_a387351.Returns.gap_values]
  simp
