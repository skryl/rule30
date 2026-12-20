import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterAlarm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Operating with a general continuation. Local marker transitions use
only rays before the new boundary. The unread suffix can therefore
be prepared for a future command that does not preserve the pulse.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def stack (i : Nat) := Twin.train history [] i

def reserve (k : Nat) (s : Tape) := Repeat.unscan (stack k) s

variable {x y s : Tape} {n i k : Nat} {u v : Trace} {w : List Bool} {a b c : Bool} {op : Mode}

theorem stableTail : Stable (feed empty empty 0) := stable _ _ _

theorem endStock (d : drop x n=prefixTape w s) : drop x (n+width w)=s := by
  rw [Rec.split,d]
  funext i
  exact late _ _ i

theorem Distance.future (h : Distance x n i) : Future x n (stack i).reverse := by
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size]
  exact h

theorem packet (f : Works u v w k) (hn : 2≤n) (h : Mark x n u)
    (d : drop x n=prefixTape w s) :
    Distance x (n+width w) k ∧ Mark (steps x (12*k)) (n+width w) v := by
  let z := feed empty empty 0
  let y := Rec.concat x n (prefixTape w z)
  have p : ∀j<n,x j=y j := fun j hj => (if_pos hj).symm
  have q : ∀j<n+width w,y j=x j := by
    intro j hj
    by_cases l : j<n
    · exact (p j l).symm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
    change drop y n r=drop x n r
    rw [show drop y n=prefixTape w z from Rec.tail _ _ _,d]
    exact early _ _ _ _ (by omega)
  obtain ⟨⟨m,_⟩,pulse⟩ := f hn ⟨Race.Guard.agree hn h.future p⟩
    (show drop y n=prefixTape w z from Rec.tail _ _ _) stableTail
  have r : Distance y (n+width w) k := pulse
  have t : Future y (n+width w) ((stack k).reverse++v) := by
    apply r.future.join
    rw [List.length_reverse,stack,train_size]
    exact m.future
  obtain ⟨g,j⟩ := Live.split (Race.Guard.agree (by omega) t q)
  rw [At,stack,train_size] at g
  rw [stack,train_size] at j
  exact ⟨g,⟨j⟩⟩

theorem shiftStock (w : List Bool) (s : Tape) (k : Nat) :
    fillTrace (stack k) (prefixTape w s)=prefixTape w (fillTrace (stack k) s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack,Twin.train,fill_append,←show stack k=Twin.train history [] k from rfl,ih]
    have g := Repeat.packed history (prefixTape w (fillTrace history (fillTrace (stack k) s)))
    rw [passiveAll,Repeat.unpacked] at g
    exact g

theorem elapsed (f : Works (register c) (register b) w k)
    (hn : 2≤n) (h : Running x n i c) (d : drop x n=prefixTape w s) :
    Running x (n+width w) (i+k) b := by
  have t : drop (steps x (12*i)) n=prefixTape w (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet f hn h.mark t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.pulses t,Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

def beforeStep (a b : Bool) (op : Mode) (s : Tape) :=
  prefixTape (command a b op) (reserve 45 s)

theorem afterStep (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=beforeStep a b op s) (l : Legal i op (sum c a b)) :
    Running (steps x 540) (n+800) (update i op (sum c a b)) (Parallel.carry c a b) ∧
    drop (steps x 540) (n+800)=s := by
  have g := elapsed (execute c a b op) hn h d
  rw [(shape a b op).2,balance l] at g
  refine ⟨g.delay,?_⟩
  have t : drop x (n+width (command a b op))=reserve 45 s := endStock d
  rw [(shape _ _ _).2] at t
  have r : trace (steps x 540) (n+800) 540=stack 45 := g.pulses.split.1
  rw [Repeat.before,r,t,reserve,Repeat.packed]

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
