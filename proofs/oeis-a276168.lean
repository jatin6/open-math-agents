import OMAStatements.S_oeis_a276168
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-!
Peter Kagey’s Coins in a Row conjectures. On an even row one player can
secure either alternating class. Relabeling some coins can change optimal
margin by at most the total absolute change to the labels.
Credit: @jatin6
-/
namespace OMA.S_oeis_a276168.Certificate
open OMA.S_oeis_a276168

private theorem move (w : List ℕ) (h : w ≠ []) :
    margin w = max ((w.headD 0:ℤ) - margin w.tail)
      ((w.reverse.headD 0:ℤ) - margin w.reverse.tail) := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have hl : ((a::w).reverse.tail).length = w.length := by simp
    simp only [margin, List.length_cons,play,List.headD_cons,List.tail_cons,hl]

private def delta (f : ℕ → ℕ) (w : List ℕ) : ℤ :=
  (w.map fun a => |(f a : ℤ)-a|).sum

private theorem delta_rev (f : ℕ → ℕ) (w : List ℕ) : delta f w.reverse = delta f w := by
  simp [delta,List.map_reverse]

private theorem sensitivity (f : ℕ → ℕ) (w : List ℕ) :
    |margin (w.map f) - margin w| ≤ delta f w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases he : w = []
    · subst w; simp [margin,play,delta]
    have step (v : List ℕ) (hv : v ≠ []) (hl : v.length=n) :
        |(((v.map f).headD 0:ℤ) - margin (v.map f).tail) -
          ((v.headD 0:ℤ) - margin v.tail)| ≤ delta f v := by
      cases v with
      | nil => contradiction
      | cons a t =>
        have hlt : t.length < n := by simp at hl; omega
        have ht := ih t.length hlt t rfl
        simp only [List.map_cons,List.headD_cons,List.tail_cons,delta,List.sum_cons] at *
        calc
          _ = |((f a:ℤ)-a) - (margin (t.map f) - margin t)| := by congr 1; ring
          _ ≤ _ := (abs_sub _ _).trans (by omega)
    have l := abs_le.mp (step w he hn)
    have hr : w.reverse ≠ [] := by simpa using he
    have r := abs_le.mp (step w.reverse hr (by simpa using hn))
    rw [delta_rev] at r
    rw [move w he, move (w.map f) (by simpa using he)]
    rw [← List.map_reverse]
    exact abs_le.mpr (by constructor <;> omega)

private theorem coins_top (n : ℕ) : (coins (n+1)).Perm ((n+1)::coins n) := by
  simp [coins,List.range_succ]

private theorem scores_iff {s : ℤ} {n : ℕ} : s ∈ scores n ↔ ∃ w, w.Perm (coins n) ∧ margin w = s := by
  simp [scores,List.mem_permutations]

private theorem mem_coins {x n : ℕ} : x ∈ coins n ↔ 1 ≤ x ∧ x ≤ n := by
  cases x with
  | zero => simp [coins]
  | succ x => simp [coins]; omega

private theorem score_ge {w : List ℕ} {n : ℕ} (h : w.Perm (coins n)) : worst n ≤ margin w :=
  Finset.min'_le _ _ (scores_iff.mpr ⟨w,h,rfl⟩)

private theorem score_le {w : List ℕ} {n : ℕ} (h : w.Perm (coins n)) : margin w ≤ best n :=
  Finset.le_max' _ _ (scores_iff.mpr ⟨w,h,rfl⟩)

private theorem min_exists (n : ℕ) : ∃ w, w.Perm (coins n) ∧ margin w = worst n :=
  scores_iff.mp (Finset.min'_mem _ _)
private theorem max_exists (n : ℕ) : ∃ w, w.Perm (coins n) ∧ margin w = best n :=
  scores_iff.mp (Finset.max'_mem _ _)

private theorem first_bound {n x : ℕ} {w : List ℕ} (hw : (x::w).Perm (coins (n+1))) :
    (x:ℤ) - margin w ≤ n+1-worst n := by
  have h := hw.trans (coins_top n)
  by_cases hx : x=n+1
  · subst x; have := score_ge h.cons_inv; omega
  have hmem := h.mem_iff.mp (List.mem_cons_self (a:=x) (l:=w))
  have hxmem : x ∈ coins n := by simpa [hx] using hmem
  have hxle := (mem_coins.mp hxmem).2
  let u := (coins n).erase x
  have hp : (coins n).Perm (x::u) := List.perm_cons_erase hxmem
  have hw' : w.Perm ((n+1)::u) := (h.trans ((hp.cons _).trans (List.Perm.swap _ _ _))).cons_inv
  let f := fun y : ℕ => if y=n+1 then x else y
  have idu : ∀ y ∈ u, f y = y := by
    intro y hy
    have := (mem_coins.mp (List.mem_of_mem_erase hy)).2
    simp [f,show y ≠ n+1 by omega]
  have um : u.map f = u := by simpa using (List.map_congr_left (g := id) idu)
  have hz : (u.map (fun y => |(f y:ℤ)-y|)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    simp [idu y hy]
  have hperm : (w.map f).Perm (coins n) := by
    have := hw'.map f
    apply this.trans
    simpa only [List.map_cons,um,show f (n+1) = x by simp [f]] using hp.symm
  have hd : delta f w = (n+1:ℕ)- (x:ℤ) := by
    unfold delta
    rw [(hw'.map _).sum_eq,List.map_cons,List.sum_cons,hz]
    simp [f,abs_of_nonpos (show (x:ℤ)-(n+1) ≤ 0 by omega)]
  have hs := abs_le.mp (sensitivity f w)
  have hb := score_ge hperm
  omega

private theorem bridge (n : ℕ) : best (n+1) = n+1 - worst n := by
  obtain ⟨w,hw,hmax⟩ := max_exists (n+1)
  have he : w ≠ [] := by
    have h := hw.length_eq; simp [coins] at h; intro hh; simp [hh] at h
  have hb (v : List ℕ) (hv : v.Perm (coins (n+1))) (hne : v ≠ []) :
      (v.headD 0:ℤ)-margin v.tail ≤ n+1-worst n := by
    cases v with
    | nil => contradiction
    | cons a t => exact first_bound hv
  have h1 := hb w hw he
  have h2 := hb w.reverse (w.reverse_perm.trans hw) (by simpa using he)
  obtain ⟨v,hv,hmin⟩ := min_exists n
  have hv' := score_le ((hv.cons (n+1)).trans (coins_top n).symm)
  rw [move w he] at hmax
  rw [move ((n+1)::v) (by simp)] at hv'
  simp only [List.headD_cons,List.tail_cons,Nat.cast_add,Nat.cast_one] at hv'
  omega

private def alt : List ℕ → ℤ
  | [] => 0
  | x :: w => (x:ℤ) - alt w

private theorem alt_snoc (w : List ℕ) (a : ℕ) :
    alt (w++[a]) = alt w + (if w.length%2=0 then (a:ℤ) else -(a:ℤ)) := by
  induction w with
  | nil => simp [alt]
  | cons x w ih =>
    simp only [List.cons_append,alt,List.length_cons,ih]
    split_ifs <;> omega

private theorem alt_reverse (w : List ℕ) :
    alt w.reverse = if w.length%2=0 then -alt w else alt w := by
  induction w with
  | nil => simp [alt]
  | cons x w ih =>
    simp only [List.reverse_cons,alt_snoc,ih,List.length_reverse,List.length_cons,alt]
    split_ifs <;> omega

private theorem alt_succ (w : List ℕ) :
    alt (w.map Nat.succ) = alt w + (if w.length%2=0 then 0 else 1) := by
  induction w with
  | nil => simp [alt]
  | cons x w ih =>
    simp only [List.map_cons,alt,ih,List.length_cons,Nat.cast_succ]
    split_ifs <;> omega

private theorem parity_strategy (w : List ℕ) :
    (w.length%2=0 → alt w ≤ margin w ∧ -alt w ≤ margin w) ∧
    (w.length%2=1 → margin w ≤ alt w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hz : w = []
    · subst w; simp [margin,play,alt]
    have bound (v : List ℕ) (hv : v ≠ []) (hl : v.length=n) :
        (n%2=0 → alt v ≤ (v.headD 0:ℤ)-margin v.tail) ∧
        (n%2=1 → (v.headD 0:ℤ)-margin v.tail ≤ alt v) := by
      cases v with
      | nil => contradiction
      | cons a t =>
        simp only [List.length_cons] at hl
        obtain ⟨he,ho⟩ := ih t.length (by omega) t rfl
        simp only [alt,List.headD_cons,List.tail_cons]
        exact ⟨fun h => by have := ho (by omega); omega,
               fun h => by have := he (by omega); omega⟩
    have ⟨le,lo⟩ := bound w hz hn
    have ⟨re,ro⟩ := bound w.reverse (by simpa using hz) (by simpa using hn)
    rw [alt_reverse,hn] at re ro
    rw [move w hz]
    constructor
    · intro he
      have h1 := le he
      have h2 := re he
      simp only [he,if_true] at h2
      exact ⟨h1.trans (le_max_left ..), h2.trans (le_max_right ..)⟩
    · intro ho
      have h1 := lo ho
      have h2 := ro ho
      simp only [ho, Nat.one_ne_zero, if_false] at h2
      exact max_le h1 h2

private def paired : ℕ → List ℕ
  | 0 => []
  | k+1 => (2*k+2)::1::(paired k).map Nat.succ

private theorem one_shift (n : ℕ) : coins (n+1) = 1 :: (coins n).map Nat.succ := by
  unfold coins
  rw [List.range_succ_eq_map]
  simp

private theorem paired_perm (k : ℕ) : (paired k).Perm (coins (2*k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ((ih.map Nat.succ).cons 1).cons (2*k+2)
    rw [←one_shift] at h
    exact h.trans (coins_top (2*k+1)).symm

private theorem paired_len (k : ℕ) : (paired k).length = 2*k := by
  simpa [coins] using (paired_perm k).length_eq

private theorem paired_alt (k : ℕ) : alt (paired k) = (k:ℤ)^2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [paired,alt,alt_succ,paired_len,ih]
    ring

private theorem paired_dev (k : ℕ) :
    delta (fun _ => k) (paired k) = (k:ℤ)^2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [paired,delta,List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at *
    simp only [Nat.cast_succ,add_sub_add_right_eq_sub] at *
    rw [ih]
    push_cast
    rw [abs_of_nonpos (by omega),abs_of_nonneg (by omega)]
    ring

private theorem same_coins (k n : ℕ) :
    margin (List.replicate n k) = if n%2=0 then 0 else k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv : List.replicate (n+1) k ≠ [] := by simp
    rw [move _ hv,List.reverse_replicate,List.replicate_succ]
    simp only [List.headD_cons,List.tail_cons,ih,max_self]
    split_ifs <;> omega

private theorem best_even (k : ℕ) : best (2*k) = (k:ℤ)^2 := by
  obtain ⟨w,hw,hm⟩ := max_exists (2*k)
  have hl : w.length = 2*k := by simpa [coins] using hw.length_eq
  have hp := hw.trans (paired_perm k).symm
  have hd : delta (fun _ => k) w = (k:ℤ)^2 :=
    ((hp.map (fun y : ℕ => |(k:ℤ)-y|)).sum_eq).trans (paired_dev k)
  have hs := abs_le.mp (sensitivity (fun _ => k) w)
  rw [List.map_const',hl,same_coins] at hs
  have ha := ((parity_strategy (paired k)).1 (by simp [paired_len])).1
  rw [paired_alt] at ha
  have hb := score_le (paired_perm k)
  simp at hs
  omega

end OMA.S_oeis_a276168.Certificate

open OMA.S_oeis_a276168 OMA.S_oeis_a276168.Certificate

theorem OMA.solution : type_of% @OMA.S_oeis_a276168.main := by
  constructor
  · intro n hn
    have h := bridge (2*n-1)
    have ht : 2*n-1+1=2*n := by omega
    rw [ht,best_even] at h
    have hcast : ((2*n-1:ℕ):ℤ) = 2*(n:ℤ)-1 := by omega
    omega
  · intro n _
    have := bridge n
    omega
