import Rule30.BobbinLogicTailBoundaryPulseSentry
import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopInput

/-! A stationary one-shot detector after a countdown machine. Adjust the
number of copying commands by at most nineteen so that the translation
always preserves the absolute phase of the eastern period-20 pattern.
The readout is valid at every tick, including times before the signal. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open HiddenTile
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Watch
open Three (western)
open Ruler (frame)
open Register (detector)
open Restart (Past)

variable {x : Row} {v : Tape} {t w : Nat} {b p : Bool}

def size (t : Nat) := (11*(t+20*78+69)+49)/10
def extra (t w : Nat) := ((↑w+Turn.origin (size t) 1-↑t)%20).toNat
def count (t w : Nat) := extra t w+1
def gates (p : Bool) (t w : Nat) : List Turn.Command :=
  ⟨true,p⟩::List.replicate (extra t w) Turn.copy
def port (t w : Nat) := Turn.origin (size t) (count t w)
def date (t w : Nat) := Turn.report (size t) (t+Turn.duration (count t w))
def bound (t w : Nat) :=
  Restart.base (Turn.extent (size t) (Turn.duration (count t w)))-4*↑t
def offset (t w : Nat) := (t:Int)-↑w-port t w
def terminal (p : Bool) (t w : Nat) := Turn.chain (size t) (gates p t w)
def tail (p : Bool) (t w : Nat) : Tape :=
  fun i => terminal p t w (port t w-1-↑i)
def placed (x : Row) (t w : Nat) := Fir.view x (offset t w)

theorem small (t w : Nat) : count t w≤20 := by unfold count extra;omega

theorem aligned (t w : Nat) : offset t w%20=0 := by
  have e : (extra t w:Int)=(↑w+Turn.origin (size t) 1-↑t)%20 := by unfold extra;omega
  unfold offset port count Turn.origin
  unfold Turn.origin at e
  omega

theorem length (p : Bool) (t w : Nat) : (gates p t w).length=count t w := by
  rw [gates,List.length_cons,List.length_replicate,count]

theorem truth (p b : Bool) (t w : Nat) :
    Turn.applyAll b (gates p t w)=(b ^^ p) := by
  have h (n : Nat) : Turn.applyAll (b ^^ p) (List.replicate n Turn.copy)=(b ^^ p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Turn.applyAll,show Turn.copy.action (b ^^ p)=(b ^^ p)
        by simp [Turn.copy,Turn.Command.action]]
      exact ih
  rw [gates,Turn.applyAll,Turn.Command.action,Bool.and_true,h]

theorem west (d : drop (western (frame x t)) (w+1)=tail p t w) :
    ∀i,i<port t w → Rule30.run (placed x t w) t i=terminal p t w i := by
  intro i l
  have a := congrFun d (port t w-1-i).toNat
  rw [drop,western,frame,tail,show port t w-1-↑(port t w-1-i).toNat=i by omega] at a
  rw [placed,Fir.view_run,Fir.view,offset,
    show ↑t-↑w-port t w+i= -↑(w+1+(port t w-1-i).toNat:Nat)+(t:Int) by omega]
  exact a

theorem alarm (e : western (frame x t) w=b)
    (d : drop (western (frame x t)) (w+1)=tail p t w) :
    Past (placed x t w) (bound t w) ∧
    ∀s,detector.fires (Rule30.run (placed x t w) s) ↔ s=date t w ∧ (b ^^ p)=true := by
  have g := west d
  constructor
  · apply Threshold.Finite.earlier (t:=t)
    intro i l
    have z := Turn.west (size t) (gates p t w)
    rw [length] at z
    rw [g i (by unfold Restart.base Turn.extent at l
                unfold port Turn.origin Turn.port Buffer.center
                omega)]
    exact z i l
  have st : Turn.State (Rule30.run (placed x t w) t) (size t) b (gates p t w) := by
    rw [Turn.State,length]
    refine ⟨?_,g⟩
    change Rule30.run (placed x t w) t (port t w)=b
    rw [placed,Fir.view_run,Fir.view,offset,Int.sub_add_cancel,
      show (↑t-↑w:Int)= -↑w+↑t by omega]
    exact e
  have v := Turn.across (rs:=[]) (gates p t w) (by rw [List.append_nil];exact st)
  rw [Turn.State,Turn.chain,List.length_nil,Turn.origin,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,truth,length,←run_add] at v
  intro s
  have f := small t w
  apply Turn.alarm _ (by unfold size Turn.duration;omega)
  rw [run_add _ (t+_) 69,←v.1]
  exact Turn.docked v.2

def load (p : Bool) (t w : Nat) := Pair.Arm.stock (tail p (t+42) (w+60))

theorem reveal (e : 2≤w) (a : Sent (frame x t) w b (Pair.Arm.stock v)) :
    western (frame x (t+42)) (w+60)=b ∧
    drop (western (frame x (t+42))) (w+61)=v := by
  let h := view (frame x t) 100
  have g := (h.history e (u:=Field.register b) (by cases b <;> decide)).mpr a.1
  have d := (h.tail (w:=w) (by omega)).trans a.2
  obtain ⟨_,q,z⟩ := Pair.Arm.drive (by omega) ⟨g⟩ d
  rw [Nat.add_assoc] at q z
  rw [Ruler.add]
  constructor
  · change drop (western _) _ 0=_
    rw [←(h.advance 42).tail (by omega)]
    exact q
  rw [←(h.advance 42).tail (by omega)]
  exact z

theorem read (e : 2≤w) (a : Sent (frame x t) w b (load p t w)) :
    western (frame x (t+42)) (w+60)=b ∧
    drop (western (frame x (t+42))) (w+61)=tail p (t+42) (w+60) :=
  reveal e a

theorem report (e : 2≤w) (a : Sent (frame x t) w b (load p t w)) :
    Past (placed x (t+42) (w+60)) (bound (t+42) (w+60)) ∧
    ∀s,detector.fires (Rule30.run (placed x (t+42) (w+60)) s) ↔
      s=date (t+42) (w+60) ∧ (b ^^ p)=true :=
  alarm (read e a).1 (read e a).2

end Watch

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
