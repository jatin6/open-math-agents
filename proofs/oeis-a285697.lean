import OMAStatements.S_oeis_a285697
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
The last three letters are zeros. A complete iterate contains exactly two
more zeros than ones, since both replacements preserve that difference.
The first one of the final 11000 ends an even-length prefix with
exactly half ones. These prefixes grow
without bound and persist in the limiting word.
Credit: @jatin6
-/

namespace OMA.S_oeis_a285697.Certificate
open OMA.S_oeis_a285697

private def tailBlock : List Bool := [true,true,false,false,false]

/-- A block starting with one cannot consume the last letter on its left. -/
private theorem split_block (w v : List Bool) :
    scan (w ++ tailBlock ++ v) =
    scan w ++ ([true,false] ++ tailBlock) ++ scan v := by
  induction w using scan.induct with
  | case1 => rfl
  | case2 b => cases b <;> rfl
  | case3 t ih => simpa only [List.cons_append, scan, List.cons.injEq, true_and] using ih
  | case4 t ih => simpa only [List.cons_append, scan, List.cons.injEq, true_and] using ih
  | case5 b t ih => simpa only [List.cons_append, scan, List.cons.injEq, true_and] using ih

private theorem grows (w : List Bool) : w.length ≤ (scan w).length := by
  induction w using scan.induct <;> simp_all [scan]; omega

private theorem counts (w : List Bool) :
    2*(scan w).count false + w.length = 2*w.count false + (scan w).length := by
  induction w using scan.induct with
  | case1 => decide
  | case2 b => cases b <;> decide
  | case3 t ih => simp [scan] at *; omega
  | case4 t ih => simp [scan] at *; omega
  | case5 b t ih => cases b <;> simp only [scan, List.length_cons, List.count_cons] at * <;> simp_all <;> omega

private theorem balance (k : ℕ) : 2*(word k).count false = (word k).length+2 := by
  induction k with
  | zero => decide
  | succ k ih => have h := counts (word k); change 2*(scan (word k)).count false = _; rw [word]; omega

private theorem ending (k : ℕ) : ∃ u, word (k+2) = u ++ tailBlock ∧ k ≤ u.length := by
  induction k with
  | zero => exact ⟨[false],rfl,by decide⟩
  | succ k ih =>
    obtain ⟨u,hu,hk⟩ := ih
    refine ⟨scan u ++ [true,false], ?_, ?_⟩
    · rw [show k+1+2 = (k+2)+1 by omega, word, hu]
      simpa [List.append_assoc,scan] using split_block u []
    · have h := grows u
      simp
      omega

/-- Certifies that the finite-iterate definition of occurrence agrees with
the limit. The finitely many early stages are included. -/
theorem nested (k : ℕ) : (word k).IsPrefix (word (k+4)) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k+2 =>
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨u,hu,_⟩ := ending k
      obtain ⟨v,hv⟩ := ih
      change (scan (word (k+2))).IsPrefix (scan (word ((k+2)+4)))
      rw [← hv, hu, split_block u v]
      refine ⟨scan v, ?_⟩
      have h := split_block u []
      simp [scan] at h
      rw [h]
      rfl


private theorem both_counts (u : List Bool) : u.count false + u.count true = u.length := by
  induction u with
  | nil => decide
  | cons b u ih => cases b <;> simp <;> omega
theorem arbitrarily_late_equalities (B : ℕ) :
    ∃ n : ℕ, B < n ∧ occurrence n (2*n) := by
  let k := B+2
  let t := 4*k + 3
  obtain ⟨u, hu, hlen⟩ := ending (t-2)
  have ht : t-2+2=t := by dsimp [t,k]; omega
  rw [ht] at hu
  have hb := balance t
  rw [hu] at hb
  simp [tailBlock,List.count_append] at hb
  have hcnt := both_counts u
  refine ⟨u.count true + 1, ?_, k, u, [true,false,false,false], hu, rfl, ?_⟩
  · dsimp [t,k] at hlen; omega
  · omega


private def excess (w : List Bool) : ℤ := 2*(w.count false : ℤ) - w.length

private theorem add_excess (u v : List Bool) : excess (u++v) = excess u + excess v := by
  simp [excess,List.count_append]; omega

private theorem small_excess (v : List Bool) : |excess v| ≤ (v.length : ℤ) := by
  have h : v.count false ≤ v.length := List.count_le_length
  rw [abs_le]; unfold excess; omega

private def near (w v : List Bool) : Prop :=
  ∀ j, ∃ i, |excess (v.take j) - excess (w.take i)| ≤ 4

private theorem chunk (a b w v : List Bool) (hab : excess a = excess b)
    (hb : b.length ≤ 4) (h : near w v) : near (a++w) (b++v) := by
  intro j
  by_cases hj : j ≤ b.length
  · refine ⟨0, ?_⟩
    rw [List.take_append_of_le_length hj]; simp only [List.take_zero]
    change |excess (b.take j) - 0| ≤ 4
    rw [sub_zero]
    have hs := small_excess (b.take j)
    simp only [List.length_take] at hs
    omega
  · obtain ⟨i,hi⟩ := h (j-b.length)
    refine ⟨a.length+i, ?_⟩
    rw [show (b++v).take j = b++v.take (j-b.length) by
      simpa only [show b.length+(j-b.length)=j by omega] using
        (List.take_length_add_append (l₁:=b) (l₂:=v) (j-b.length)),
      List.take_length_add_append, add_excess, add_excess, hab]
    simpa only [add_sub_add_left_eq_sub] using hi

private theorem cut_step (w : List Bool) : near w (scan w) := by
  induction w using scan.induct with
  | case1 => intro j; exact ⟨j,by simp [scan]⟩
  | case2 b => intro j; exact ⟨j,by simp [scan]⟩
  | case3 t ih => exact chunk [false,false] [true,false,false,false] t (scan t) (by decide) (by decide) ih
  | case4 t ih => exact chunk [true,false] [false,true] t (scan t) (by decide) (by decide) ih
  | case5 b t ih => exact chunk [b] [b] (true::t) (scan (true::t)) rfl (by simp) ih

private theorem cut_bound (k j : ℕ) : |excess ((word k).take j)| ≤ 4*(k:ℤ)+2 := by
  induction k generalizing j with
  | zero =>
    have hs := small_excess ((word 0).take j)
    simp [word] at hs ⊢
    omega
  | succ k ih =>
    obtain ⟨i,hi⟩ := cut_step (word k) j
    have h := ih i
    rw [abs_le] at h hi ⊢
    simp only [word,Nat.cast_succ]
    omega

/-- The added tail between stages two and six has its own permanent suffix.
After k rewrites it contributes at least k extra letters. -/
private theorem tail_growth (k : ℕ) :
    ∃ v, word (k+2+4) = word (k+2) ++ (v ++ tailBlock) ∧ k ≤ v.length := by
  induction k with
  | zero => exact ⟨[false,true,true,false,true,true,false],rfl,by decide⟩
  | succ k ih =>
    obtain ⟨v,hv,hl⟩ := ih
    obtain ⟨u,hu,_⟩ := ending k
    refine ⟨scan v ++ [true,false], ?_, ?_⟩
    · change scan (word (k+2+4)) = scan (word (k+2)) ++ _
      rw [hv,hu,split_block]
      have h1 := split_block u []
      have h2 := split_block v []
      simp [scan] at h1 h2
      rw [h1,h2]
      simp [List.append_assoc]
    · have hg := grows v; simp; omega

private theorem long_word (k : ℕ) : k*k ≤ (word (4*k+3+4)).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨v, hv, hl⟩ := tail_growth (4*k+3+2)
    rw [show 4*(k+1)+3+4 = (4*k+3+2)+2+4 by omega,hv]
    simp only [List.length_append]
    have he : 4*k+3+2+2=4*k+3+4 := by omega
    rw [he]
    nlinarith

private theorem nested_many {i j : ℕ} (h : i ≤ j) :
    (word (4*i+3)).IsPrefix (word (4*j+3)) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j h ih =>
    rw [show 4*(j+1)+3 = 4*j+3+4 by omega]
    exact ih.trans (nested _)

private theorem uniform_bound {n p : ℕ} (hp : occurrence n p) (k : ℕ) (hk : p ≤ k*k) :
    |(2*n:ℤ)-p| ≤ 16*(k:ℤ)+34 := by
  obtain ⟨i,u,v,hu,hn,hp⟩ := hp
  let target := word (4*(k+1)+3)
  have hlen : p ≤ target.length := by
    simpa [target,show 4*(k+1)+3=4*k+3+4 by omega] using hk.trans (long_word k)
  have hcut : (word (4*i+3)).take p = target.take p := by
    rcases le_total i (k+1) with a | a
    · obtain ⟨s,hs⟩ := nested_many a
      change _ = (word (4*(k+1)+3)).take p
      rw [← hs,List.take_append_of_le_length (by rw [hu,hp]; simp)]
    · obtain ⟨s,hs⟩ := nested_many a
      rw [← hs,List.take_append_of_le_length hlen]
  have hc := cut_bound (4*(k+1)+3) p
  change |excess (target.take p)| ≤ _ at hc
  rw [← hcut,hu,hp] at hc
  simp [List.take_append,List.take_of_length_le (show u.length ≤ u.length+1 by omega)] at hc
  have hh : excess (u++[true]) = -((2*n:ℤ)-p) := by
    have eq := both_counts u
    rw [hn,hp]; simp [excess,List.count_append]; omega
  rw [hh, abs_neg] at hc
  omega

/-- The limit in the first half of Kimberling's conjecture does hold. -/
theorem ratio_limit : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
    |(p:ℝ)/n - 2| < ε := by
  intro ε he
  obtain ⟨A,ha⟩ := exists_nat_gt (max (64:ℝ) (96/ε))
  have ha64 : 64 < A := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) ha)
  have har : 96/ε < A := lt_of_le_of_lt (le_max_right _ _) ha
  have hae := (div_lt_iff₀ he).mp har
  refine ⟨(A+1)*(16*A+50)+1, ?_⟩
  intro n p hn h
  let k := p/A + A + 1
  have ha0 : 0 < A := by omega
  have hp : p ≤ k*k := by
    have hh := Nat.mod_add_div p A
    have hr := Nat.mod_lt p ha0
    have h1 : A ≤ k := Nat.le.step (Nat.le_add_left A _)
    have h2 : p/A+1 ≤ k := by dsimp [k]; omega
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith
  have hu := uniform_bound h k hp
  rw [abs_le] at hu
  have hd := Nat.div_mul_le_self p A
  have h1 : p ≤ 2*n + 16*k+34 := by omega
  have h2 : 2*n ≤ p + 16*k+34 := by omega
  have ap := Nat.mul_le_mul_left A h1
  have aq := Nat.mul_le_mul_left A h2
  have hconst : A*(16*A+50) ≤ n := by nlinarith
  dsimp [k] at ap aq
  have h3 : A*p ≤ 2*A*n+16*p+n := by nlinarith
  have h4 : 2*A*n ≤ A*p+16*p+n := by nlinarith
  have pp : p ≤ 4*n := by
    by_contra! no
    have ar : (64:ℝ) ≤ A := by exact_mod_cast (show 64 ≤ A by omega)
    have nr : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have qr : (4:ℝ)*n < p := by exact_mod_cast no
    have rel : (A:ℝ)*p ≤ 2*A*n+16*p+n := by exact_mod_cast h3
    nlinarith only [rel,qr,nr,mul_nonneg (sub_nonneg.mpr ar) (sub_nonneg.mpr qr.le),
      mul_nonneg (sub_nonneg.mpr ar) nr]
  have hz : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have haR : (0:ℝ) < A := by exact_mod_cast ha0
  have plus : A*p ≤ 2*A*n+65*n := by omega
  have minus : 2*A*n ≤ A*p+65*n := by omega
  have pr : (A:ℝ)*p ≤ 2*A*n+65*n := by exact_mod_cast plus
  have mr : 2*(A:ℝ)*n ≤ A*p+65*n := by exact_mod_cast minus
  have hh := mul_lt_mul_of_pos_right hae hz
  rw [abs_lt]
  constructor
  · have hlow : (2-ε)*n < p := by
      by_contra! hr
      have scale := mul_le_mul_of_nonneg_left hr haR.le
      nlinarith only [mr,hh,hz,scale]
    have := (lt_div_iff₀ hz).mpr hlow
    linarith
  · have hhigh : (p:ℝ) < (ε+2)*n := by
      by_contra! hr
      have scale := mul_le_mul_of_nonneg_left hr haR.le
      nlinarith only [pr,hh,hz,scale]
    have := (div_lt_iff₀ hz).mpr hhigh
    linarith

end OMA.S_oeis_a285697.Certificate

private theorem OMA.S_oeis_a285697.Certificate.hit_3 :
    OMA.S_oeis_a285697.occurrence 3 5 := by
  let w := OMA.S_oeis_a285697.word (4+3)
  exact ⟨1,w.take 4,w.drop 5,by decide,by decide,by decide⟩

private theorem OMA.S_oeis_a285697.Certificate.hit_4 :
    OMA.S_oeis_a285697.occurrence 4 10 := by
  let w := OMA.S_oeis_a285697.word (4+3)
  exact ⟨1,w.take 9,w.drop 10,by decide,by decide,by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285697.main) := by
  intro h
  have hbad := (h.2 3 5 OMA.S_oeis_a285697.Certificate.hit_3).2
  norm_num at hbad
