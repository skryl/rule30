import Rule30.BobbinLogicTailPush
import Rule30.BobbinLogicReturnCallsAges

/-!
A pop and a simultaneous appendant push on the original five-rule queue.
A controller certificate has only two word equations per branch, regardless
of either stack's size. Extra shifts allow arbitrarily long appendants.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open Drift (Sends)
open Ages (digit units suffix)
set_option Elab.async false
set_option maxRecDepth 12000

def input (b : Bool) (q : Nat) := Ages.A' b ++ idle (37*q) ++ suffix
def post (b : Bool) (q : Nat) := Ages.body b ++ idle (37*q) ++ suffix
def output (b : Bool) (q : Nat) := Ages.first b ++ post b q
def close (b : Bool) (q : Nat) := Ages.toBody b ++ idle (37*q) ++ suffix ++ [3]
def finalPhase (b : Bool) (q : Nat) := Ages.toHead b ++ close b q

theorem length (b : Bool) (q : Nat) : (input b q).length = 81+37*q := by
  simp only [input,List.length_append,idle,List.length_replicate,
    show (Ages.A' b).length=73 by cases b <;> rfl,show suffix.length=8 by rfl]
  omega

theorem cycle (b : Bool) (q : Nat) : 3::finalPhase b q=input b q++[3] := by
  simp only [input,finalPhase,close,Ages.A',List.append_assoc]; rfl

theorem out (b : Bool) (q : Nat) :
    output b q=Ages.X' b ++ idle (37*q) ++ suffix := by
  simp only [output,post,Ages.X',List.append_assoc]

theorem pop (b : Bool) (q x : Nat) :
    Sends (input b q) (units (5*x+digit b)) (output b q) (units x) := by
  have a := ((Ages.head' b).thenRun (Sends.empty (idle (37*q)))).thenRun (Sends.empty suffix)
  have c := ((Ages.bulk' b).thenRun (fixed (37*q))).thenRun Ages.grows
  have r : Sends (output b q) (units (5*x)) (output b q) (units x) := by
    rw [out,units,Action.rep.mul]
    exact Scale.copies c x
  rw [input,out,Nat.add_comm,units,Action.rep.add]
  rw [out] at r
  exact a.join r

structure Program where
  middle : Tape
  last : Tape

def loaded (c : Program) (x y : Nat) : State :=
  ⟨3,units x ++ c.middle ++ Reel.ticks 2 y ++ c.last⟩

def Works (q : Nat) (n z : Bool → Nat) (c : Program) (f : Bool → Program) :=
  ∀b, Sends (output b q) c.middle (path b q (n b)) ((f b).middle ++ Reel.ticks 2 (z b)) ∧
    Sends (path b q (n b)) c.last (finalPhase b q) (f b).last

/-- This implication also applies to any future regenerative controller.
The proof of the actual sweep equality has no horizon premise. -/
theorem run {q : Nat} {n z : Bool → Nat} {c : Program} {f : Bool → Program}
    (h : Works q n z c f) (b : Bool) (x y : Nat) :
    turns (loaded c (5*x+digit b) y) (81+37*q) =
      loaded (f b) x (z b+5^(n b)*y) := by
  obtain ⟨u,v⟩ := h b
  have g := (((pop b q x).join u).join (pushes b q (n b) y)).join v
  have k := Scale.closes (p:=3) (q:=3) (i:=input b q)
    (a:=units (5*x+digit b) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [g.1];exact cycle b q)
  rw [g.2,length] at k
  simpa only [loaded,Reel.ticks_add,List.append_assoc] using k

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
