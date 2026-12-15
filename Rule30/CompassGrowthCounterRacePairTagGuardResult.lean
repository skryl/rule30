import Rule30.CompassGrowthCounterRacePairTagGuardWave

/-!
The same fixed detector is exact on three unedited inputs, on
insertion, on a later deletion, and on both changes in sequence.
All first-hit assertions include every tick starting at zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Guard

def play (n : Nat) (k : Kind) := run (code.row (input n k))

def splice (r : Nat → Row) (t : Nat) (z : Row) (u : Nat) :=
  if u<t then r u else run z (u-t)

def add (n : Nat) (i : Int) :=
  splice (play n (some false)) (start n 0) (raiseAt (PairTag.cold n) i)

def cut (r : Nat → Row) (t : Nat) := splice r t (put (r t) false)

structure Returning (r : Nat → Row) (t : Nat) : Prop where
  dark : ∀u,¬detect (r u)
  moves : ∀u,r (t+u)=run (r t) u
  cycle : Cycle (r t)

variable {r : Nat → Row} {n t : Nat} {i : Int} {z : Row}

theorem ordinary (n : Nat) :
    first (play n none) (date (3*loops n+1)) ∧
    first (play n (some false)) (date (3*loops n+2)) ∧
    Returning (play n (some true)) (start n 0) := by
  rw [play,play,play,encoded,encoded,encoded,(dates n).1,(dates n).2]
  refine ⟨?_,?_,live n,fun u => run_add ..,running n 0⟩
  · rw [seed,if_neg (by decide)];exact short n
  rw [seed,if_neg (by decide)];exact cold n

theorem inserted (n : Nat) (h : i=10 ∨ i=11) :
    Returning (add n i) (start n 0) := by
  obtain ⟨_,_,c⟩ := raised n h
  have m (u : Nat) :
      add n i (start n 0+u)=run (raiseAt (PairTag.cold n) i) u := by
    rw [add,splice,if_neg (by omega),Nat.add_sub_cancel_left]
  have a : add n i (start n 0)=raiseAt (PairTag.cold n) i := m 0
  refine ⟨?_,fun u => by rw [m,a],by rw [a];exact c⟩
  intro u
  by_cases e : u<start n 0
  · rw [add,splice,if_pos e]
    exact (ordinary n).2.1.2 _ (by rw [(dates n).2,turn_start];omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [m]
  exact held (c j) (by omega)

theorem Returning.lap (a : Returning r t) (j : Nat) : Returning r (t+11*j) := by
  refine ⟨a.dark,?_,by rw [a.moves];exact a.cycle.again j⟩
  intro u
  rw [Nat.add_assoc,a.moves,a.moves,run_add]

theorem Returning.erase (a : Returning r t) :
    let u := t+1
    let q := cut r u
    Feed (r t) ∧ Block (r u) ∧
    At (state 1 [true,false]) (q u) ∧
    At (state 2 [false]) (q (u+1)) ∧
    At (state 0 []) (q (u+10)) ∧ first q (u+10) := by
  dsimp only
  have m (j : Nat) : cut r (t+1) (t+1+j)=run (put (r (t+1)) false) j := by
    rw [cut,splice,if_neg (by omega),Nat.add_sub_cancel_left]
  have p : Block (r (t+1)) := by rw [a.moves];exact a.cycle.block
  have f : first (run (put (r (t+1)) false)) 10 := by
    rw [a.moves]
    exact erased a.cycle.marker
  refine ⟨a.cycle.feed,p,?_,by rw [m];exact p.terminal.1,
    by rw [m];exact p.terminal.2.1,by rw [m];exact f.1,?_⟩
  · rw [m 0];exact p.branch
  intro u e
  by_cases l : u<t+1
  · rw [cut,splice,if_pos l];exact a.dark _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [m]
  exact f.2 _ (by omega)

theorem after_laps (n j : Nat) (h : i=10 ∨ i=11) :
    let u := tap n j
    first (cut (play n (some true)) u) (u+10) ∧
    first (cut (add n i) u) (u+10) := by
  have d : tap n j=start n 0+11*j+1 := by rw [tap_eq];unfold start stamp;omega
  rw [d]
  exact ⟨(((ordinary n).2.2.lap j).erase).2.2.2.2.2,
    (((inserted n h).lap j).erase).2.2.2.2.2⟩

end Guard

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
