import Rule30.QuickReturn

/-!
Counting transfers directly on the physical orbit. Seven of the twelve
cells in the observation window identify the clock phase and the remaining
data specify a transfer. There is no schedule or timing input to the row.
-/
namespace Rule30.Quick.Return

def phase (u : Row) : Bool :=
  u (-6) && !u (-5) && u (-4) && !u (-3) && u (-2) && !u (-1) && u 0

def seen (u : Row) : Bool :=
  phase u && u 1 && u 2 && !u 3 && (u 4 || u 5)

private theorem alignment (d x : Nat) (hd : d<8) :
    phase (state d x)=decide (d=0) := by
  have h : ∀ j : Fin 8, phase (state j.val 0)=decide (j.val=0) := by decide +kernel
  exact h ⟨d,hd⟩

theorem marker {x : Nat} (r : Ready x) : seen (row x)=transfer x := by
  unfold row seen
  rw [alignment _ _ (by decide)]
  change (true && x.testBit 0 && x.testBit 1 && !x.testBit 2 &&
    (x.testBit 3 || x.testBit 4)) = _
  rw [r.1,Bool.true_and,Bool.and_self];rfl

theorem off (x d : Nat) (h : 0<d) (l : d<8) : seen (state d x)=false := by
  simp [seen,alignment _ _ l,show d≠0 by omega]

theorem detect {x : Nat} (r : Ready x) (t : Nat) :
    seen (run (row x) t) = (decide (t%8=0) && transfer (word x (t/8))) := by
  have u := r.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at u
  rw [u]
  by_cases e : t%8=0
  · rw [e];exact marker (r.stable _)
  rw [off _ _ (by omega) (by omega),decide_eq_false e,Bool.false_and]

/-- Number of transfers strictly before time t. -/
def count (u : Row) : Nat → Nat
  | 0 => 0
  | t+1 => count u t + (seen (run u t)).toNat

theorem count_add (u : Row) (t n : Nat) : count u (t+n)=count u t + count (run u t) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [←Nat.add_assoc,count,ih,run_add,count,Nat.add_assoc]

theorem count_zero {u : Row} {n : Nat} (h : ∀ j<n, seen (run u j)=false) :
    count u n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,h _ (by omega),ih (fun j hj => h j (by omega))];rfl

theorem unique {u : Row} {s t : Nat} (p : seen (run u s)=true)
    (q : seen (run u t)=true) (e : count u s=count u t) : s=t := by
  have strict : ∀ i j, seen (run u i)=true → i<j → count u i<count u j := by
    intro i j h l
    have a := count_add u (i+1) (j-(i+1))
    rw [Nat.add_sub_of_le (by omega),count,h] at a
    simp only [Bool.toNat_true] at a
    omega
  by_cases l : s<t
  · have := strict _ _ p l; omega
  by_cases g : t<s
  · have := strict _ _ q g; omega
  omega

theorem sum_passes {x : Nat} (r : Ready x) {n : Nat}
    (h : ∀ j<n, transfer (word x j)=false) : count (row x) (8*n)=0 := by
  apply count_zero
  intro j hj
  rw [detect r,h _ (by omega),Bool.and_false]

theorem advance {x : Nat} (r : AtPort x) :
    count (row x) (8 * span x)=1 ∧ run (row x) (8 * span x)=row (jump x) := by
  refine ⟨?_,by rw [r.1.round,word_jump]⟩
  have a : count (row x) 8=1 := by
    have h : count (run (row x) 1) 7=0 := by
      apply count_zero
      intro j hj
      rw [←run_add,detect r.1,decide_eq_false (by omega : ¬(1+j)%8=0),Bool.false_and]
    rw [show 8=1+7 by decide,count_add,h,count,run,marker r.1,r.2];rfl
  rw [span,Nat.mul_add,Nat.mul_one,count_add,a,r.1.pass,sum_passes r.1.next (seek r.1.next).2.2]

theorem indexed {x : Nat} (r : AtPort x) (n : Nat) :
    count (row x) (8*rounds x n)=n ∧ run (row x) (8*rounds x n)=row (visit x n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds,Nat.mul_add,count_add,run_add,ih.1,ih.2,(advance (live r n)).1,
      (advance (live r n)).2,visit]
    exact ⟨rfl,rfl⟩

/-- Transfer indexes are zero-based. -/
def due (x n : Nat) := 8*delay x + 8*rounds (locate x) n
def read (x n : Nat) := (visit (locate x) n).testBit 3

def Shows (u : Row) (n t : Nat) (b : Bool) : Prop :=
  count u t=n ∧ seen (run u t)=true ∧ run u t 4=b ∧ Sends (run u t)

theorem Shows.cells {u : Row} {n t : Nat} {b : Bool} (h : Shows u n t b) :
    run u (t+4) 2=b ∧ run u (t+8) 1=b ∧ run u (t+8) 2=b := by
  rw [run_add,run_add u t 8,←h.2.2.1]
  exact ⟨h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

theorem Shows.after {u : Row} {n t : Nat} {b : Bool} {v : Row} {k m : Nat}
    (s : Shows v n t b) (h : run u k=v) (a : count u k=m) :
    Shows u (m+n) (k+t) b := by
  unfold Shows
  rw [count_add,run_add,a,h,s.1];exact ⟨rfl,s.2⟩

theorem sample {x : Nat} (r : Ready x) (n : Nat) :
    Shows (row x) n (due x n) (read x n) := by
  obtain ⟨_,p,h⟩ := seek r
  have q := live p n
  have e : run (row x) (8*delay x)=row (locate x) := r.round _
  obtain ⟨a,b⟩ := indexed p n
  unfold Shows due
  rw [count_add,run_add,sum_passes r h,e,a,b,marker q.1,Nat.zero_add]
  exact ⟨rfl,q.2,rfl,q.1.sends q.2⟩

theorem bounded {x : Nat} (r : Ready x) (n : Nat) :
    8*n ≤ due x n ∧ due x n ≤ 128+136*n := by
  obtain ⟨p,q,_⟩ := seek r
  have := duration q n
  unfold due
  omega

end Rule30.Quick.Return
