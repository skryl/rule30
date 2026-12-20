import Rule30.GridRevisitClockRailParityCrossShift

/-!
Assemble a pair of stable records into a control path. The joined
interface is at an earlier reference. The first tick and both cells
it changes are ordinary forward observations. The shift is an exact
identity about inverse scans, not a stationary alarm.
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

structure Cell where
  width : Nat
  length : Nat
  first : Nat
  second : Bool → Nat
  before : Trace
  after : Trace
  pre : End
  middle : End
  post : End
  beginGain : Nat
  middleGain : Bool → Nat
  endGain : Nat
  incoming : PathCheck (origin 0) pre first width beginGain
  start : Alignment pre middle before beginGain
  into : ∀ b, PathCheck middle post (second b) length (middleGain b)
  increase : Nat
  finish : Alignment post (origin (15*increase)) after endGain
  next : Nat → Nat
  rule : ∀j, j+middleGain (j != 0)=next j+endGain
  long : 2≤length
  swap : second true=second false ^^^ 3
  low : (second false).testBit 0=false
  high : (second false).testBit 1=true
  quiet : middle.rear.take 1=[cold]
  sounding : middle.clock.take 1=[hot]

namespace Cell

variable (c : Cell) {x s : Tape} {n i j : Nat}

def line (b : Bool) (s : Tape) := Rec.concat (c.second b).testBit c.length s
def wire (s : Tape) := send cold (c.line false s)
def size := c.width+c.length
def ref := 1+c.before.length

def Ready (x : Tape) (n i j : Nat) (s : Tape) :=
  Joint (steps x c.ref) n (i+1) j false ∧
  Window (steps x c.ref) n c.width c.first.testBit ∧ drop x (n+c.width)=c.wire s

theorem same (b : Bool) (s : Tape) (r : Nat) (h : 1<r) :
    c.line b s r=c.line false s r := by
  rw [line,line,Rec.concat,Rec.concat]
  split
  · cases b
    · rfl
    have v : Nat.testBit 3 r=false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) h))
    rw [c.swap,Nat.testBit_xor,v,Bool.xor_false]
  rfl

theorem pair (b : Bool) (s : Tape) : c.line b s 0=b ∧ c.line b s 1=(!b) := by
  have p := c.long
  rw [line,Rec.concat,Rec.concat,if_pos (by omega),if_pos (by omega)]
  cases b
  · exact ⟨c.low,c.high⟩
  rw [c.swap,Nat.testBit_xor,Nat.testBit_xor,c.low,c.high]
  exact ⟨rfl,rfl⟩

theorem load (b : Bool) (s : Tape) :
    fill (if b then hot else cold) (c.wire s)=c.line b s := by
  have v : fill cold (c.wire s)=c.line false s := Repeat.fillSend _ _
  cases b
  · exact v
  have h := (congrFun v 0).trans (c.pair false s).1
  change (c.wire s 0 ^^ false)=false at h
  rw [Bool.xor_false] at h
  have z := (congrFun v 1).trans (c.pair false s).2
  change (c.wire s 1 ^^ (c.wire s 0 || false))=true at z
  rw [h] at z
  have w : c.wire s 1=true := by simpa using z
  funext i
  match i with
  | 0 => rw [(c.pair true s).1,fill,h];rfl
  | 1 => rw [(c.pair true s).2,fill,w,h];rfl
  | i+2 =>
    rw [c.same true _ _ (by omega)]
    exact congrFun v (i+2)

theorem middleAt (hn : 2≤n) (h : c.Ready x n i j s) :
    Holds (steps x 1) (n+c.width) c.middle i j := by
  have q := via c.incoming hn (enter h.1) h.2.1
  rw [ref,steps_add] at q
  exact earlier c.start q

theorem contact (hn : 2≤n) (h : c.Ready x n i j s) :
    state (push x) (n+c.width)=(if j != 0 then hot else cold) := by
  have p := (c.middleAt hn h).rear
  have first {u : Trace} {q : Carry} (a : At (steps x 1) (n+c.width) u)
      (e : u.take 1=[q]) : state (push x) (n+c.width)=q := by
    rw [←List.take_append_drop 1 u,e] at a
    exact (List.cons.inj (At.take (a:=[q]) (b:=u.drop 1) a).1).1
  cases j with
  | zero => exact first p c.quiet
  | succ j =>
    rw [show (j+1 != 0)=true by simp]
    exact first (At.take (a:=c.middle.clock) (b:=train c.middle.clock c.middle.rear j) p).1
      c.sounding

theorem port (hn : 2≤n) (h : c.Ready x n i j s) :
    drop (steps x 1) (n+c.width)=c.line (j != 0) s := by
  have e := Repeat.before x (n+c.width) 1
  change drop (steps x 1) _=fill (state (push x) (n+c.width)) (drop x (n+c.width)) at e
  rw [e,c.contact hn h,h.2.2,c.load]

theorem rearm {y : Tape} {b : Bool} {k r : Nat} (l : j+c.middleGain b=r+c.endGain)
    (hk : 2≤k) (m : Holds y k c.middle i j) (u : drop y k=c.line b s) :
    Joint (passes y c.after.length) (k+c.length) (i+c.increase+1) r false ∧
    drop (passes y c.after.length) (k+c.length)=Repeat.unscan c.after s := by
  have z := via (c.into b) hk m (fun a p => (congrFun u a).trans (if_pos p))
  rw [l] at z
  have q := z.rear
  rw [c.finish.rear] at q
  have e := (At.take (a:=c.after) (b:=train pulse Turn.endMark r) q).1
  refine ⟨exit (earlier c.finish ?_),?_⟩
  · rw [cancel];exact z
  have d := Repeat.before (passes y c.after.length) (k+c.length) c.after.length
  rw [cancel,show trace y (k+c.length) c.after.length=c.after from e,Rec.split y,u,line,
    Rec.tail] at d
  rw [d,Repeat.unpacked]

theorem result (hn : 2≤n) (h : c.Ready x n i j s) :
    let y := passes (steps x 1) c.after.length
    Joint y (n+c.size) (i+c.increase+1) (c.next j) false ∧
    drop y (n+c.size)=Repeat.unscan c.after s := by
  rw [size,←Nat.add_assoc]
  exact c.rearm (c.rule j) (by omega) (c.middleAt hn h) (c.port hn h)

end Cell

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
