import Rule30.PrizeGaps

/-!
An alternating column with a long succession of five-gaps forces part
of an exact Rule 30 orbit of temporal period 10 and spatial period 155.
A strip of this orbit has a unique previous strip after discarding a
short suffix. Pulling it back twenty ticks moves the right end 155 sites
left and the left end twenty sites left. At the moving edge the strip
would require a black cell in the blank half-line.
-/

namespace Rule30.Center.Alt.Five

/-- Bit j is the cell j sites to the left of the distinguished column.
The ten rows can be generated column by column, starting with the center
0101010101 and left neighbor 0111111111, using left permutivity. -/
private def pattern : Nat → Nat
  | 0 => 0x73064a8217f45894adb208a8eba265538d902ac
  | 1 => 0x4e8dfac73406d5f7a92f1dad8a37dd5e59786ab
  | 2 => 0x38d902ace60c95042fe8b1295b641151d744caa
  | 3 => 0x659786ab9d1bf58e680dabef525e3b5b146fbab
  | 4 => 0x1d744caa71b20559cc192a085fd16252b6c822a
  | 5 => 0x3146fbabcb2f0d573a37eb1cd01b57dea4bc76b
  | 6 => 0x2b6c822a3ae89954e3640ab398325410bfa2c4a
  | 7 => 0x6a4bc76b628df757965e1aae746fd639a036afb
  | 8 => 0xbfa2c4a56d9045475d132a9c6c815673064a82
  | _ => 0x1a036afbd4978ed6c51beeaf2cbc355ce8dfac7

private def bit (t j : Nat) := (pattern (t%10)).testBit (j%155)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem pattern_ok : ∀ t : Fin 10, ∀ j : Fin 155,
    bit (t.val+1) (j.val+1) =
      localRule (bit t.val (j.val+2)) (bit t.val (j.val+1)) (bit t.val j.val) := by
  decide +kernel

private theorem rule (t j : Nat) :
    bit (t+1) (j+1) = localRule (bit t (j+2)) (bit t (j+1)) (bit t j) := by
  have h := pattern_ok ⟨t%10,by omega⟩ ⟨j%155,by omega⟩
  simpa only [bit,Nat.mod_add_mod,Nat.mod_mod] using h

private theorem pair (t : Nat) :
    bit t 0 = decide (t%2=1) ∧ bit t 1 = decide (t%10≠0) := by
  have test : ∀ k : Fin 10, bit k.val 0 = decide (k.val%2=1) ∧
      bit k.val 1 = decide (k.val≠0) := by decide +kernel
  have h := test ⟨t%10,by omega⟩
  simpa only [bit,Nat.mod_mod,show t%10%2 = t%2 by omega] using h

private def periodicRow (t : Nat) : Row := fun j => bit t ((-j % 155).toNat)

private theorem periodic_step (t : Nat) :
    step (periodicRow t) = periodicRow (t+1) := by
  funext j
  let k := ((-(j+1)) % 155).toNat
  have h := rule t k
  simp only [step,periodicRow,bit] at h ⊢
  rw [show ((-(j-1))%155).toNat%155 = (k+2)%155 by unfold k;omega,
    show ((-j)%155).toNat%155 = (k+1)%155 by unfold k;omega]
  exact h.symm

/-- A two-sided periodic background genuinely realizes consecutive
five-gaps forever. The edge hypothesis in the finite-duration bound
therefore matters. -/
theorem orbit :
    ∃ x : Row, (∀ j, x (j+155) = x j) ∧
      (∀ t, run x t 0 = decide (t%2=1) ∧ run x t (-1) = decide (t%10≠0)) := by
  have atTime (t : Nat) : run (periodicRow 0) t = periodicRow t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih,periodic_step]
  refine ⟨periodicRow 0,?_,?_⟩
  · intro j
    unfold periodicRow
    rw [show (-(j+155))%155=(-j)%155 by omega]
  intro t
  rw [atTime]
  exact pair t

private theorem short_zero (u : Nat) :
    ∃ j, u ≤ j ∧ j < u+7 ∧ bit 0 j = true := by
  have test : ∀ i : Fin 155, (∀ k : Fin 7, bit 0 (i.val+k.val) = false) → False := by
    decide +kernel
  apply Classical.byContradiction
  intro none
  apply test ⟨u%155,by omega⟩
  intro k
  simp only [bit,Nat.mod_add_mod]
  have low : bit 0 (u+k.val) = false := by
    cases eq : bit 0 (u+k.val) with
    | false => rfl
    | true => exact False.elim (none ⟨_,by omega,by omega,eq⟩)
  exact low

/-- After j inverse steps, discard this many sites at the right.
The last cut rounds up to the end of a complete spatial period. -/
private def cut : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 12
  | 3 => 17
  | 4 => 28
  | 5 => 35
  | 6 => 43
  | 7 => 47
  | 8 => 53
  | 9 => 61
  | 10 => 68
  | 11 => 74
  | 12 => 87
  | 13 => 97
  | 14 => 101
  | 15 => 110
  | 16 => 116
  | 17 => 128
  | 18 => 132
  | 19 => 136
  | _ => 155

/-- Read the prescribed outputs from right to left. Given two arbitrary
input bits, each output determines one further input bit on the left. -/
private def unwind (t a : Nat) (r c : Bool) : Nat → Bool × Bool
  | 0 => (r,c)
  | j+1 =>
    let p := unwind t a r c j
    (p.2,localRule (bit t (a+j)) p.2 p.1)

private theorem cuts : ∀ k : Fin 20,
    cut k.val < cut (k.val+1) ∧ cut (k.val+1) ≤ 135+(k.val+1) ∧
    ∀ r c : Bool, unwind (20-k.val) (cut k.val) r c (cut (k.val+1)-cut k.val) =
      (bit (20-(k.val+1)) (cut (k.val+1)-1), bit (20-(k.val+1)) (cut (k.val+1))) := by
  decide +kernel

private def Strip (x : Row) (i : Int) (t a b : Nat) :=
  ∀ j : Nat, a ≤ j → j ≤ b → x (i-j) = bit t j

variable {x : Row} {i : Int} {t k a b c L : Nat}

private theorem Strip.unwind_ok (h : Strip (step x) i t a b)
    (d : Nat) (room : a+d ≤ b+1) :
    unwind t a (x (i-a+1)) (x (i-a)) d =
      (x (i-↑(a+d)+1), x (i-↑(a+d))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have out := h (a+d) (by omega) (by omega)
    rw [unwind,ih (by omega),← out,step,localRule,
      show i-↑(a+(d+1))=i-↑(a+d)-1 by omega,Int.sub_add_cancel]
    simp [localRule]

private theorem Strip.pull (h : Strip (step x) i (t+1) a b) (lt : a < c)
    (room : c ≤ b+1)
    (unique : ∀ r v, unwind (t+1) a r v (c-a) = (bit t (c-1),bit t c)) :
    Strip x i t c (b+1) := by
  have start := h.unwind_ok (c-a) (by omega)
  rw [unique,Nat.add_sub_of_le (by omega : a ≤ c)] at start
  have chain (m : Nat) (stop : c+m ≤ b+1) :
      x (i-↑(c+m)+1) = bit t (c+m-1) ∧ x (i-↑(c+m)) = bit t (c+m) := by
    induction m with
    | zero => exact Prod.mk.inj start.symm
    | succ m ih =>
      obtain ⟨r,v⟩ := ih (by omega)
      have out := h (c+m) (by omega) (by omega)
      have wanted := rule t (c+m-1)
      rw [show c+m-1+1=c+m by omega,show c+m-1+2=c+(m+1) by omega] at wanted
      rw [step,localRule,r,v,wanted,localRule,Bool.xor_left_inj] at out
      rw [show i-↑(c+(m+1))=i-↑(c+m)-1 by omega,Int.sub_add_cancel,
        show c+(m+1)-1=c+m by omega]
      exact ⟨v,out⟩
  intro j l r
  have atJ := (chain (j-c) (by omega)).2
  rwa [Nat.add_sub_of_le l] at atJ

private theorem block (h : Strip (run x 20) i 0 0 L) (room : 135 ≤ L) :
    Strip x (i-155) 0 0 (L-135) := by
  have back (j : Nat) (hj : j ≤ 20) :
      Strip (run x (20-j)) i (20-j) (cut j) (L+j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      obtain ⟨lt,bound,check⟩ := cuts ⟨j,by omega⟩
      change cut j < cut (j+1) at lt
      change cut (j+1) ≤ 135+(j+1) at bound
      have old := ih (by omega)
      have tick : 20-j=20-(j+1)+1 := by omega
      rw [tick,run] at old
      rw [tick] at check
      apply old.pull lt (by omega) check
  have earlier : Strip x i 0 155 (L+20) := back 20 (by decide)
  intro j lo hi
  have atJ := earlier (155+j) (by omega) (by omega)
  rw [show i-↑(155+j) = i-155-j by omega,bit,Nat.add_mod_left] at atJ
  exact atJ

private theorem blocks (h : Strip (run x t) i 0 0 L)
    (time : 20*k ≤ t) (room : 135*k ≤ L) :
    Strip (run x (t-20*k)) (i-155*k) 0 0 (L-135*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have old := ih (by omega) (by omega)
    rw [show t-20*k = t-20*(k+1)+20 by omega,run_add] at old
    have earlier := block old (by omega)
    rwa [show i-155*↑k-155 = i-155*↑(k+1) by omega,
      show L-135*k-135=L-135*(k+1) by omega] at earlier

/-- Start with a black cell at the observed site and all cells to its left
white. Even an arbitrary right ray cannot extend this particular strip
past the edge of a pulled-back row. -/
private theorem too_long (edge : Edge x i)
    (h : Strip (run x t) i 0 0 L) (length : t+7 ≤ L+40*(t/175)) : False := by
  let m := t/175
  have room : 135*m ≤ L := by unfold m; omega
  have time : 20*m ≤ t := by unfold m; omega
  have older := blocks h time room
  obtain ⟨j,lo,hi,on⟩ := short_zero (t-175*m+1)
  have good := older j (by omega) (by unfold m at *;omega)
  have white := (edge.after (t-20*m)).2 (i-155*m-j) (by unfold m at *;omega)
  rw [white,on] at good
  contradiction

variable {T s : Nat}

/-- The center and the left neighbor give the first two columns of a
triangle. Each further column is recovered until one tick of data remains. -/
private theorem triangle (pos : 0 < L)
    (pair_match : ∀ t < L, run x (s+t) i = bit t 0 ∧ run x (s+t) (i-1) = bit t 1) :
    Strip (run x s) i 0 0 L := by
  have cols (j t : Nat) (room : j+t < L) :
      run x (s+t) (i-↑j) = bit t j ∧ run x (s+t) (i-↑j-1) = bit t (j+1) := by
    induction j generalizing t with
    | zero => simpa using pair_match t (by omega)
    | succ j ih =>
      obtain ⟨r,v⟩ := ih t (by omega)
      have out := (ih (t+1) (by omega)).2
      rw [← Nat.add_assoc,run,step,Int.sub_add_cancel,localRule,r,v,rule,localRule,
         Bool.xor_left_inj] at out
      rw [show i-↑(j+1)=i-↑j-1 by omega]
      exact ⟨v,out⟩
  intro j _ r
  cases j with
  | zero => simpa using (pair_match 0 pos).1
  | succ j =>
    rw [show i-↑(j+1)=i-↑j-1 by omega]
    exact (cols j 0 (by omega)).2

private theorem five_strip (ph : Phase x i T) (pos : 0 < L)
    (regular : ∀ m : Nat, 2*m < L → q x i T (k+m) = decide (m%5=0)) :
    Strip (run x (T+2*k)) i 0 0 L := by
  apply triangle pos
  intro t ht
  obtain ⟨center,left⟩ := pair t
  rw [center,left]
  let m := t/2
  rcases (show t=2*m ∨ t=2*m+1 by unfold m;omega) with even|odd
  · rw [show T+2*k+t=T+2*(k+m) by omega,(ph (k+m)).1,(ph.left (k+m)).1,
      regular _ (by omega),decide_eq_false (show ¬ t%2=1 by omega)]
    by_cases hit : m%5=0
    · rw [decide_eq_true hit,decide_eq_false (show ¬t%10≠0 by omega)]
      exact ⟨rfl,rfl⟩
    rw [decide_eq_false hit,decide_eq_true (show t%10≠0 by omega)]
    exact ⟨rfl,rfl⟩
  rw [show T+2*k+t=T+2*(k+m)+1 by omega,(ph (k+m)).2,(ph.left (k+m)).2,
    decide_eq_true (show t%2=1 by omega),decide_eq_true (show t%10≠0 by omega)]
  exact ⟨rfl,rfl⟩

/-- An explicit upper bound on the duration of a train of five-gaps.
The variable L counts actual ticks, hence the factor two in the samples. -/
theorem duration (ph : Phase x i T) (edge : Edge x i) (pos : 0 < L)
    (regular : ∀ m : Nat, 2*m < L → q x i T (k+m) = decide (m%5=0)) :
    L+40*((T+2*k)/175) < T+2*k+7 := by
  exact Nat.lt_of_not_ge (too_long edge (five_strip ph pos regular))

/-- The first exit from five is controlled by inverse strip propagation.
The bound uses the start time of the first five, with no separate cost
for the onset of alternation. -/
theorem exit_five (ph : Phase x i T) (edge : Edge x i)
    (g : Gap (q x i T) k 5) :
    ∃ v e, k ≤ v ∧ (T+2*v)+40*((T+2*k)/175)+4 ≤ 2*(T+2*k) ∧
      Gap (q x i T) v 5 ∧ Gap (q x i T) (v+5) e ∧ e ≠ 5 := by
  apply Classical.byContradiction
  intro none
  let L := T+2*k+7-40*((T+2*k)/175)
  have pos : 0 < L := by unfold L; omega
  have train (n : Nat) (room : 10*n < L) : Gap (q x i T) (k+5*n) 5 := by
    induction n with
    | zero => simpa using g
    | succ n ih =>
      have now := ih (by omega)
      obtain ⟨e,h⟩ := ph.next now.last
      have eq : e=5 := by
        apply Classical.byContradiction
        intro ne
        exact none ⟨k+5*n,e,by omega,by unfold L at room;omega,now,h,ne⟩
      subst e
      rwa [show k+5*(n+1)=k+5*n+5 by omega]
  have regular (m : Nat) (room : 2*m < L) :
      q x i T (k+m) = decide (m%5=0) := by
    have h := train (m/5) (by omega)
    by_cases eq : m%5=0
    · rw [decide_eq_true eq,show k+m=k+5*(m/5) by omega,h.first]
    rw [decide_eq_false eq,h.zeros _ (by omega) (by omega)]
  have bad := duration ph edge pos regular
  unfold L at bad
  omega

end Rule30.Center.Alt.Five

namespace Rule30.Center
open Alt

/-- Under eventual alternation a single seed forces the pattern
0, nine ones, 0, three or five ones, 0 on the immediate left.
The asymptotic coefficient in the deadline is 124/35. -/
theorem center_period_two_strip_switch {T : Nat} (rep : Repeats Counter.one 0 T 2)
    (N : Nat) :
    ∃ t e, N ≤ t ∧ 35*t ≤ 124*max N (T+100)+3112 ∧ (e=4 ∨ e=6) ∧
      Gap (leftLow Counter.one 0) t 10 ∧ Gap (leftLow Counter.one 0) (t+10) e := by
  obtain ⟨s,lo,hi,ph⟩ := phase single rep
  obtain ⟨u,L,R,g⟩ := ph.early_five single (max 50 ((N+1-s)/2)) (by omega) (by omega)
  simp only [Int.sub_self,Int.toNat_zero,Nat.add_zero] at R
  obtain ⟨v,e,l,r,a,h,ne⟩ := Five.exit_five ph single g
  have b := ph.bounds h
  have short : e ≠ 4 := by
    rintro rfl
    exact ph.no_five_four (by omega) a h
  have entry := ph.translate a
  have leave := ph.translate h
  rw [show s+2*(v+5) = s+2*v+10 by omega] at leave
  have time : s+2*u ≤ 2*max N (T+100)+30 := by omega
  exact ⟨s+2*v,2*e,by omega,by omega,by omega,entry,leave⟩

end Rule30.Center
