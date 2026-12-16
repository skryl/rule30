import Rule30.CompassGrowthCounterRacePairTagShiftHeads

/-!
At every command, including the first empty one, the ordinary
phase matches the fixed clock. The head read on every nonempty
command is one raw bit with uniform polarity. The detector has
no phase input and is silent at every earlier raw tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def date (i : Nat) := slot (i/2)+i%2
def duration (c : Config) : Nat := if c.phase.val%2=0 then 1 else 10

structure Exact (w : Tape) (z : Row) (i : Nat) : Prop where
  clock : (source w i).phase=phase i
  head : ¬CTS.halted (source w i) → (source w i).tape.head?=some (read (run z (date i)))
  empty : CTS.halted (source w i) ↔ detector.fires (run z (date i))
  dark : Quiet z (date i)

variable {n i k : Nat} {w : Tape} {z : Row}

theorem date_even (i : Nat) : date (2*i)=slot i := by unfold date slot;omega
theorem date_odd (i : Nat) : date (2*i+1)=slot i+1 := by unfold date slot;omega

theorem Exact.pace (a : Exact w z i) :
    date i+duration (source w i)=date (i+1) := by
  rw [duration,a.clock]
  unfold date phase slot
  dsimp only
  split <;> omega

theorem finite_live (l : i<8*block n) : ¬CTS.halted (source (finite n) i) := by
  intro f
  have g := finite_head l
  rw [show (source (finite n) i).tape=[] from f] at g
  contradiction

theorem extra_live (n k i : Nat) : ¬CTS.halted (source (extra n k) i) := by
  intro f
  have g := extra_head n k i
  rw [show (source (extra n k) i).tape=[] from f] at g
  contradiction

theorem finite_exact (l : i≤8*block n) : Exact (finite n) (dry n) i := by
  have a := dry_first n
  have d : date i≤slot (4*block n) := by unfold date slot;omega
  refine ⟨rotation ?_,?_,?_,fun _ h => a.2 _ (by omega)⟩
  · intro j h
    rw [finite_head (by omega)]
    simp
  · intro f
    have h : i<8*block n := by
      apply Nat.lt_of_not_ge
      intro g
      rw [show i=8*block n by omega,terminal] at f
      exact f rfl
    obtain ⟨p,q⟩ := dry_reads (n:=n) (i:=i/2) (by omega)
    rw [finite_head h,date,aligned]
    rcases show i%2=0 ∨ i%2=1 by omega with b|b
    · rw [b,Nat.add_zero,p];rfl
    rw [b,q];rfl
  by_cases e : i=8*block n
  · rw [e,terminal,show date (8*block n)=slot (4*block n) by unfold date slot;omega]
    exact iff_of_true rfl a.1
  exact iff_of_false (finite_live (by omega)) (a.2 _ (by unfold date slot;omega))

theorem extra_exact (h : k≤n) (i : Nat) : Exact (extra n k) (wet n k) i := by
  refine ⟨rotation ?_,?_,iff_of_false (extra_live n k i) (wet_never h _),fun _ _ => wet_never h _⟩
  · intro j _
    rw [extra_head];simp
  intro _
  rw [extra_head,date,aligned]
  by_cases l : i<4*block k
  · obtain ⟨p,q⟩ := first_reads h (i:=i/2) (by omega)
    rw [if_pos l]
    rcases show i%2=0 ∨ i%2=1 by omega with b|b
    · rw [b,Nat.add_zero,p];rfl
    rw [b,q];rfl
  obtain ⟨p,q⟩ := later_reads h (i:=i/2) (by omega)
  rw [if_neg l]
  rcases show i%2=0 ∨ i%2=1 by omega with b|b
  · rw [b,Nat.add_zero,p];rfl
  rw [b,q];rfl

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
