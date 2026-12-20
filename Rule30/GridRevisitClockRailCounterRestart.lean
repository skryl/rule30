import Rule30.GridRevisitClockRailCounter

/-!
An eleven-ray branch. The first incoming pulse, if present, supplies
the new marker bit. Both markers of an empty train produce a low bit.
The outgoing marker starts a fresh count at zero with the exact
four-trit history needed by any of the arithmetic records.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

def fork : Nat := 0xc8
def bit (i : Nat) := !(i==0)

variable {x s : Tape} {n i : Nat} {a b p : Bool}

theorem table (z a : Bool) :
    examine 9 fork (pulse.take 4) (Guard.front a z) (Turn.lead (!z))=true := by
  cases z <;> cases a <;> decide +kernel

theorem signal (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 11 fork.testBit) :
    Primed x (n+11) pulse 0 (Turn.lead (bit i)) := by
  refine ⟨rfl,(w.sweep h.incoming).trans (by decide +kernel),rfl,?_⟩
  exact examine_ok hn w h.incoming (Guard.source h) (table _ _)

def pin (s : Tape) := Rec.concat fork.testBit 11 s

theorem release (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pin s) :
    Primed x (n+11) pulse 0 (Turn.lead (bit i)) ∧ drop x (n+11)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  exact ⟨signal hn h w,e⟩

theorem contact (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pin s) :
    steps x 1 n=bit i ∧ steps x 1 (n+1)=bit i := by
  have t := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at t
  rw [(Guard.pair h).1,d] at t
  refine ⟨(congrFun t 0).trans ?_,(congrFun t 1).trans ?_⟩ <;>
    unfold bit <;> cases (i==0) <;> rfl

def room (p : Bool) (s : Tape) :=
  Rec.concat (word p) 713 (Repeat.unscan (train pulse [] 33) s)

theorem charge (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=room p s) :
    Primed (steps x 495) (n+713) pulse (15*(i+(p != b).toNat)) (Turn.lead b) ∧
      drop (steps x 495) (n+713)=s := by
  have e := (one (p:=p) hn h d).1
  have u : i+gain p b=i+(p != b).toNat+33 := by cases p <;> cases b <;> rfl
  rw [u] at e
  cases p
  · exact Guard.continueAt (w:=minusBits) (by decide) d e
  exact Guard.continueAt (w:=plusBits) (by decide) d e

theorem branch (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pin (room p s)) :
    Primed (steps x 495) (n+724) pulse (15*(p != bit i).toNat) (Turn.lead (bit i)) ∧
      drop (steps x 495) (n+724)=s := by
  obtain ⟨u,v⟩ := release hn h d
  have q := charge (i:=0) (by omega) u v
  rw [Nat.zero_add] at q
  exact q

end Rule30.Grid.Revisit.ClockRail.Machine.Restart
