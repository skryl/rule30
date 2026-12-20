import Rule30.GridRevisitClockRailParityCrossCell

/-!
Load a whole record at its common reference. The chosen bit at
that reference is a prediction. An earlier, physical contact is
high exactly when the prediction fails. With a valid prediction
the gate loaded at that earlier tick is the same fixed wire in
both branches.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Cell

variable (c : Cell) {x s : Tape} {n i j r : Nat} {b : Bool}

def shift := c.before.length+c.after.length
def field (b : Bool) (s : Tape) :=
  Rec.concat c.first.testBit c.width
    (fillTrace c.before (c.line b (fillTrace c.after s)))

theorem view (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=c.field b s) :
    let y := passes x c.before.length
    Holds y (n+c.width) c.middle i j ∧
    drop y (n+c.width)=c.line b (fillTrace c.after s) := by
  have w : Window x n c.width c.first.testBit := fun t l => (congrFun d t).trans (if_pos l)
  have z := via c.incoming hn (enter h) w
  have m := z.rear
  rw [c.start.rear] at m
  have u : trace x (n+c.width) c.before.length=c.before :=
    (At.take (a:=c.before) (b:=train c.middle.clock c.middle.rear j) m).1
  refine ⟨earlier c.start (by rw [cancel];exact z),?_⟩
  have e := Repeat.before (passes x c.before.length) (n+c.width) c.before.length
  rw [cancel,u,Rec.split x,d,field,Rec.tail] at e
  have a := congrArg (Repeat.unscan c.before) e
  rw [Repeat.unpacked,Repeat.unpacked] at a
  exact a.symm

theorem value (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=c.field b s) :
    state (passes x c.before.length) (n+c.width)=(if j != 0 then hot else cold) := by
  have p := (c.view hn h d).1.rear
  have first {u : Trace} {q : Carry}
      (a : At (passes x c.before.length) (n+c.width) u)
      (e : u.take 1=[q]) : state (passes x c.before.length) (n+c.width)=q := by
    rw [←List.take_append_drop 1 u,e] at a
    exact (List.cons.inj (At.take (a:=[q]) (b:=u.drop 1) a).1).1
  cases j with
  | zero => exact first p c.quiet
  | succ j =>
    rw [show (j+1 != 0)=true by simp]
    exact first (At.take (a:=c.middle.clock) (b:=train c.middle.clock c.middle.rear j) p).1
      c.sounding

theorem mismatch (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=c.field b s) :
    passes x c.ref (n+c.width)=(b ^^ (j != 0)) := by
  let y := passes x c.before.length
  have m : drop (scan y) (n+c.width)=send (state y (n+c.width)) (drop y (n+c.width)) :=
    handover _ _
  have u : state y (n+c.width)=(if j != 0 then hot else cold) := c.value hn h d
  have z : drop y (n+c.width)=c.line b (fillTrace c.after s) := (c.view hn h d).2
  rw [u,z] at m
  rw [ref,Nat.add_comm,passes_add]
  apply (congrFun m 0).trans
  rw [send,carry,carry,(RingScan.signal _ _).1,(c.pair b _).1]
  cases (j != 0) <;> rfl

theorem carry (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=c.field b s)
    (bal : j+c.middleGain b=r+c.endGain) :
    Joint (passes x c.shift) (n+c.size) (i+c.increase+1) r false ∧
    drop (passes x c.shift) (n+c.size)=s := by
  obtain ⟨m,u⟩ := c.view hn h d
  have z := c.rearm bal (by omega) m u
  rw [Repeat.unpacked] at z
  rw [shift,passes_add,size,←Nat.add_assoc]
  exact z

end Cell

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
