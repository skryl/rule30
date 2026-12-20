import Rule30.GridRevisitMajorityTrailPort

/-!
The same raw stock handles an independent arbitrary number of pulses. Advance by each record's fixed pulse cost to leave both count and unconsumed western tape intact.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

structure Delayed (x : Tape) (n i : Nat) (v : Trace) : Prop where
  pulses : Distance x n i
  mark : Mark (steps x (12*i)) n v

theorem transmit {p : Tape → Tape} {m : Nat}
    (g : Panel u v p m k) (hn : 2≤n) (h : Delayed x n i u)
    (d : drop x n=p (reserve k s)) :
    Delayed (steps x (12*k)) (n+m) i v ∧ drop (steps x (12*k)) (n+m)=s := by
  have e : drop (steps x (12*i)) n=p (fillTrace (stack i) (reserve k s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,g.shift]
  obtain ⟨a,b⟩ := g.issue hn h.mark e
  have t := g.through h.pulses e
  have f : Distance x (n+m) (k+i) := by
    rw [Distance,Nat.add_comm k,Nat.mul_add,steps_add,Nat.add_comm (12*i),
        Profile.join,reverse_cancel,show trace _ _ _=_ from a,
        show trace _ _ _=_ from t,Nat.add_comm i,←append_train]
  refine ⟨⟨f.split.2,?_⟩,?_⟩
  · rw [←steps_add,Nat.add_comm,steps_add]
    exact b
  · rw [Repeat.before,show trace _ _ _=stack k from f.split.1,g.after d,reserve,Repeat.packed]

def Ready (x : Tape) (n i : Nat) (r : Word) := Delayed x n i (marker r)
def init (s : Tape) := tape boot (reserve 20 s)
def slot (z : Bool) (s : Tape) := tape (word z) (reserve 4 s)
def exit (s : Tape) := tape emit (reserve 13 s)

theorem beginRun (hn : 2≤n) (h : Running x n i false) (d : drop x n=init s) :
    Ready (steps x 240) (n+380) i 0 ∧ drop (steps x 240) (n+380)=s :=
  transmit start hn ⟨h.pulses,h.mark⟩ d

theorem write (hn : 2≤n) (h : Ready x n i r) (d : drop x n=slot z s) :
    Ready (steps x 48) (n+76) i (change r z) ∧ drop (steps x 48) (n+76)=s :=
  transmit (panel r z) hn h d

theorem Ready.tipMark (h : Ready x n i r) : Delayed x n i (short (tip r)) := by
  obtain ⟨l,e⟩ := piece r
  have q := h.mark.future
  rw [e,←List.reverse_reverse (short (tip r))] at q
  have a := (Live.split q).1
  rw [At,List.length_reverse] at a
  exact ⟨h.pulses,⟨a⟩⟩

theorem handoff (hn : 2≤n) (h : Ready x n i r) (d : drop x n=exit s) :
    Delayed (steps x 156) (n+218) i (Field.Pair.label (output (tip r))) ∧
    drop (steps x 156) (n+218)=s := transmit (finish _) hn h.tipMark d

end Trail

end Rule30.Grid.Revisit.Majority
