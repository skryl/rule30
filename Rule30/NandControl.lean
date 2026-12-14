import Rule30.NandCapacity

/-!
One-cell tests of the two selectors. The first selector is
the output of a physical NOR gate. The second selector is
independent of the running NAND computation. It can be
changed even after the stored result has been replaced.
-/
namespace Rule30.NandPair.Sweep
open Pulse BlockReturn
open Forward (put)
open NorPacket (relative shifted)

set_option maxRecDepth 20000

theorem gate (p : Program) (s : Bool) {i n : Nat} (hi : i ≤ n) :
    NorSweep.Gate (cell (seed p s) (whenAt n 0 i+36)) (left i+197) (!eval p s i) false := by
  have q := (program p s i).1
  have h := suffix p s hi 0 36
  have e : left i+197+↑(clock i+36:Nat) = index i-18 := by unfold left clock index;omega
  constructor
  · rw [h _ (by omega),cell,show left i+197-1+↑(clock i+36:Nat)=index i-18-1 by omega]
    exact q.high
  · rw [h _ (by omega),cell,e]
    exact q.op
  rw [h _ (by omega),cell,show left i+197+1+↑(clock i+36:Nat)=index i-18+1 by omega]
  exact q.data

theorem early (p : Program) (s : Bool) (i : Nat) (b : Bool) :
    Pair (cell (put (cell (seed p s) (clock i+37)) (left i+196) b) 118)
      i b (p i).1 (p i).2 := by
  have h := actual_ready p s i
  let v := at37 (run (seed p s) (clock i)) (index i) (eval p s i) b
  have e : put (cell (seed p s) (clock i+37)) (left i+196) b = relative v (clock i+37) := by
    unfold v
    rw [at37,unchanged10 h,← run_add,← run_add]
    funext k
    have eq : k=left i+196 ↔ k+↑(clock i+37:Nat)=index i-18 := by unfold left index clock;omega
    rw [put,relative,put]
    simp only [eq,cell]
  rw [e]
  obtain ⟨a,c,d,f⟩ := geometry i
  have q := preloaded h (eval p s i) b
  have k := selected h (eval p s i) b
  simp only [Nat.zero_add] at q k
  constructor
  · rw [← shifted,relative,show left i+↑(clock i+37+118:Nat)=index i-96 by omega]
    exact q.1
  · rw [← shifted,relative,show right i+↑(clock i+37+118:Nat)=index i-69 by omega]
    exact q.2
  · rw [← Writeback.step_rows,← shifted]
    constructor <;> rw [relative]
    · rw [show left i-1+↑(clock i+37+(118+5):Nat)=index i-91-1 by omega]
      exact k.1.high
    · rw [show left i+↑(clock i+37+(118+5):Nat)=index i-91 by omega]
      exact k.1.op
    rw [show left i+1+↑(clock i+37+(118+5):Nat)=index i-91+1 by omega]
    exact k.1.data
  rw [← Writeback.step_rows,← shifted]
  constructor <;> rw [relative]
  · rw [show right i-1+↑(clock i+37+(118+5):Nat)=index i-64-1 by omega]
    exact k.2.1.high
  · rw [show right i+↑(clock i+37+(118+5):Nat)=index i-64 by omega]
    exact k.2.1.op
  rw [show right i+1+↑(clock i+37+(118+5):Nat)=index i-64+1 by omega]
  exact k.2.1.data

/-- Change the first selector alone, at the actual NOR output.
Both preloads survive. The selected update switches. -/
theorem first_test (p : Program) (s : Bool) {i n : Nat} (hi : i ≤ n) (b : Bool) :
    Pair (cell (put (cell (seed p s) (whenAt n 0 i+37)) (left i+196) b) 118)
      i b (p i).1 (p i).2 := by
  apply (early p s i b).agree
  apply Above.after
  intro k hk
  rw [put,put,suffix p s hi 0 37 k hk]

/-- The third operation is one raw Rule 30 update. Independently
change the current storage bit and either control of its OR gate.
Their OR toggles the stored bit on its original ray. -/
theorem third_test (r : Row) (a : Int) (u v w : Bool) :
    cell (put (put (put r a u) (a+1) v) (a+2) w) 1 a = (u ^^ (v || w)) := by
  rw [Pulse.tick,Pulse.start,Pulse.start,Pulse.start]
  simp [put,show a≠a+2 by omega,show a≠a+1 by omega,show a+1≠a+2 by omega]

/-- Intervening only at the copy affects the result exactly
when the adjacent input is zero. -/
theorem copy_test (p : Program) (s : Bool) {i n : Nat} (hi : i ≤ n) (b : Bool) :
    let v := whenAt n 2 i
    let a := left i
    let x := eval p s i
    let y := (p i).1
    let z := (p i).2
    cell (put (cell (seed p s) (v+179)) (a+1) b) 1 a =
      (two x y z ^^ (b || (x && !z))) := by
  have e := visit p s hi 2
  dsimp only
  rw [Pulse.tick,Pulse.start,Pulse.start,Pulse.start]
  simp only [put,if_neg (by omega : left i ≠ left i+1),if_pos rfl,if_true,
    if_neg (by omega : left i+2 ≠ left i+1),e.later,e.masked]

end Rule30.NandPair.Sweep
