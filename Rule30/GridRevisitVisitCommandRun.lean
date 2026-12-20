import Rule30.GridRevisitVisitCommandPaths

/-!
In physical time, an arbitrary incoming high register and an arbitrary
western odometer survive the same finite approach. The countdown
transfers all its pulses into the odometer. A selected 29-tick program
then acts on this live sum.
-/
namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {u : Opcode}

def beginAt (i : Nat) := 168+12*i
def finish (i : Nat) := 197+12*i

theorem arrive (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) (side q b a)) :
    let p := n+252
    Distance x p (i+13) ∧
    Mark (steps x (12*(i+13))) p (Field.register true++payload u) := by
  have t : drop (steps x (12*i)) n=
      prefixTape (plate u) (fillTrace (stack i) (side q b a)) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (instruction u) hn h.mark t
  have v : Distance x (n+width (plate u)) (i+13) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.pulses t,Nat.add_comm i 13,append_train]
  rw [(widths u).1] at v y
  dsimp only
  rw [Nat.mul_add,steps_add]
  exact ⟨v,y⟩

theorem live (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) (side q b a)) :
    let z := steps x (beginAt i)
    Future z (n+252) (payload u) ∧ drop z (n+252)=side q b (a+i+14) := by
  obtain ⟨g,y⟩ := arrive hn h d
  have t := endStock (w:=plate u) d
  rw [(widths u).1] at t
  have m : Future (steps x (12*(i+13))) (n+252)
      ((Field.register true).reverse.reverse++payload u) := y.future
  obtain ⟨p,v⟩ := Live.split m
  have e : (Field.register true).reverse.length=12 := rfl
  rw [At,e] at p
  rw [e] at v
  dsimp only
  rw [show beginAt i=12*(i+13)+12 by unfold beginAt;omega,steps_add]
  refine ⟨v,?_⟩
  rw [Repeat.before,p,Repeat.before,show trace _ _ _=stack (i+13) from g,t,Visit.add,
    Saturate.same (Visit.low _ _ _).opened]
  exact Visit.add q b (a+(i+13)) 1 |>.trans
    (congrArg (side q b) (by omega))

theorem output (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) (side q b a)) :
    drop (steps x (finish i)) (n+252)=
      fillTrace (payload u).reverse (side q b (a+i+14)) := by
  obtain ⟨p,v⟩ := live hn h d
  rw [Future,(widths u).2] at p
  rw [show finish i=beginAt i+29 by unfold finish beginAt;omega,steps_add,
    Repeat.before,p,v]

theorem memory (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) (side q b a)) (k : Nat) :
    decode q b (payload u).reverse (drop (steps x (finish i)) (n+252)) k =
      (a+i+14)%2^k := by
  rw [output hn h d]
  exact Visit.read _ _ _ _ _

end Rule30.Grid.Revisit.Visit.Command
