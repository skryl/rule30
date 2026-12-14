import Rule30.QuickMarker

/-!
An entry point halfway through a pass. Bit 1 of the word is physical
cell 2, where a transfer arrives. The same interface works initially
and at the first transfer, with an optional diagnostic replacement.
-/
namespace Rule30.Quick.Return

def half (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => Watched.tick (clock (4+n)) (half x n)

def resume (x : Nat) := half x 4
abbrev Safe (x : Nat) := (half x 3).testBit 0=false ∧ Ready (resume x)

def start (x : Nat) := state 4 x
def date (x : Nat) := 4 + 8*delay (resume x)
def incoming (x : Nat) := (locate (resume x)).testBit 3
def replace (x : Nat) (b : Bool) := capture (sweep (locate (resume x)) 4) b

variable {x : Nat}

theorem Safe.run_half (a : Safe x) {d : Nat} (l : d≤4) :
    run (start x) d = state (4+d) (half x d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),one,half,←Nat.add_assoc]
    intro h
    rw [show d=3 by omega];exact a.1

theorem Safe.entry (a : Safe x) :
    run (start x) 4=row (resume x) ∧ count (start x) 4=0 := by
  refine ⟨a.run_half (by decide : 4≤4), count_zero ?_⟩
  intro j h
  rw [a.run_half (by omega),off _ _ (by omega) (by omega)]

theorem Safe.first (a : Safe x) :
    run (start x) (date x) = row (locate (resume x)) ∧
    Shows (start x) 0 (date x) (incoming x) := by
  have h := a.entry
  obtain ⟨_,p,e⟩ := seek a.2
  have r : run (start x) (date x) = row (locate (resume x)) := by
    rw [date,run_add,h.1,a.2.round];rfl
  refine ⟨r,?_⟩
  unfold Shows
  rw [r,marker p.1,date,count_add,h.1,h.2,sum_passes a.2 e]
  exact ⟨rfl,p.2,rfl,p.1.sends p.2⟩

theorem Safe.replaced (a : Safe x) (b : Bool) :
    put (run (start x) (date x+4)) b = start (replace x b) ∧
    Safe (replace x b) ∧ enable (resume (replace x b))=b := by
  have p := (seek a.2).2.1
  rw [run_add,a.first.1,p.1.partial 4 (by decide),capture_state]
  obtain ⟨u,h,q⟩ := capture_good p.1 p.2 b
  exact ⟨rfl,⟨u,h⟩,q⟩

theorem Safe.continue (a : Safe x) :
    run (start x) (date x+4)=start (replace x (incoming x)) ∧
    count (start x) (date x+4)=1 := by
  have p := (seek a.2).2.1
  obtain ⟨e,h⟩ := a.first
  have same : put (run (start x) (date x+4)) (incoming x)=run (start x) (date x+4) := by
    funext i
    by_cases b : i=2
    · subst i;exact h.cells.1.symm
    · rw [put,if_neg b]
  refine ⟨same.symm.trans (a.replaced _).1,?_⟩
  have z : count (run (row (locate (resume x))) 1) 3=0 := by
    apply count_zero
    intro j hj
    rw [←run_add,detect p.1,decide_eq_false (by omega : ¬(1+j)%8=0),Bool.false_and]
  rw [count_add,h.1,e,show 4=1+3 by decide,count_add,z,count,run,marker p.1,p.2]
  rfl

def atTime (x n : Nat) := 4+due (resume x) n
def output (x n : Nat) := read (resume x) n

theorem Safe.after (a : Safe x) (n : Nat) :
    Shows (start x) n (atTime x n) (output x n) := by
  have s := (sample a.2 n).after a.entry.1 a.entry.2
  rw [Nat.zero_add] at s;exact s

theorem Safe.ordinary (a : Safe x) (n : Nat) :
    let z := replace x (incoming x)
    Shows (start x) (1+n) (date x+4+atTime z n) (output z n) := by
  have s := (a.replaced (incoming x)).2.1
  exact (s.after n).after a.continue.1 a.continue.2

theorem Safe.comparison (a : Safe x) (b : Bool) (n : Nat) :
    let z := replace x b
    Shows (put (run (start x) (date x+4)) b) n (atTime z n) (output z n) := by
  rw [(a.replaced b).1]
  exact (a.replaced b).2.1.after n

end Rule30.Quick.Return
