import Rule30.BobbinLogicTailMirrorCarrySelectPair

/-! During the two-way call, each independently sized string of 0s can
sit between two controlled outputs. The same two phase histories
preserve every 0 and return to the decoder so the layout can repeat. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports
open Select (entry slot leaving border view)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def phaseAt (b : Bool) (p : Digit) := if b then 1+p else p

theorem move (b : Bool) (p q : Digit) (v : Tape) :
    send (phaseAt b p) (Latch.writeState p ⟨q,v⟩)=⟨phaseAt b q,view b v⟩ := by
  let w := Latch.writeState p ⟨q,v⟩
  have base : send p w=⟨q,v⟩ := Latch.state _ _
  cases b with
  | false => exact base
  | true =>
    have y := Suffix.translate w 1 p
    rw [base] at y
    have e := Action.translate w (1+p)
    have f := Action.translate w p
    rw [base] at f
    rw [(show ∀x z : Digit,1+x+z=1+(x+z) by decide) p,←f] at e
    change send (1+p) w=⟨1+q,Suffix.rotate 1 v⟩
    cases z : send (1+p) w with
    | mk r u =>
      rw [z] at e y
      change r=1+q at e
      change u=Suffix.rotate 1 v at y
      rw [e,y]

def wire (x y : Tape) (p q : Digit) (v : Tape) :=
  convert x y (Latch.writeState p ⟨q,v⟩)

theorem cross {x y i j v u : Tape} (p q : Digit) (b : Bool) (l : x.length=y.length)
    (h : Sends i (view b v) j u) :
    Sends ((x++[phaseAt b p])++i) (wire x y p q v) ((y++[phaseAt b q])++j) u := by
  have s : Sends x (wire x y p q v) y (Latch.writeState p ⟨q,v⟩) := realizes _ _ _ l
  exact (s.thenRun (Sends.row (move b p q v))).thenRun h

def base : Tape := [0,0,0,0]
def lane (b : Bool) : Tape := if b then [3,0,2,4] else [2,1,1,4]
def dock (b : Bool) := base++[phaseAt b 0]++slot b
def route (b : Bool) := base++[phaseAt b 0]++lane b

def outward : Tape := [2,2,2,0,0,2,0,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,2]
def inward : Tape := [2,0,0,2,2,0,2,2,2,0,0,0,0,2,2,2,2,0,0,0,2,2]

theorem out (b : Bool) : Sends (slot b) (view b outward) (lane b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem back (b : Bool) : Sends (lane b) (view b inward) (slot b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem unit (b : Bool) : Sends (route b) [0] (route b) [0] := by
  apply Reel.sound
  cases b <;> decide +kernel

def zeros (n : Nat) := Action.rep [0] n
def start := wire (Gate.stem .zero) base 4 0 Select.front
def stop (f : Bool → Digit) :=
  wire base [4,1,4,4] 0 4 (Select.tune (f false) (f true)++Select.rear)
def gap (f : Bool → Tape) := wire base base 0 0 (Select.body f)
def store (n : Nat) := wire base base 0 0 outward++zeros n++wire base base 0 0 inward

theorem beginAt (r : Bank) :
    Sends (Select.path r.low) (r.data++start) (dock r.low) (ones r.units) := by
  have a := (keep (Gate.retain .zero) r.units).join (Gate.drive .zero r.low)
  have g := (keep (Select.retain r.low) r.units).join (Select.readMark r.low)
  have h := a.thenRun g
  rw [List.append_nil] at h
  have y := cross (x:=Gate.stem .zero) (y:=base) 4 0 r.low rfl (Select.beginAt r.low)
  rw [show phaseAt r.low 4=Gate.cursor .zero r.low by cases r.low <;> rfl] at y
  simpa only [List.append_nil] using h.join y

theorem endAt (b : Bool) (f : Bool → Digit) :
    Sends (dock b) (stop f) (border b (f b)) [] := by
  have a := Select.tuneFor (f false) (f true) b
  rw [show (if b then f true else f false)=f b by cases b <;> rfl] at a
  have g := a.join (Select.finish b (f b))
  rw [←Select.append] at g
  have y := cross (x:=base) (y:=[4,1,4,4]) 0 4 b rfl g
  rw [show phaseAt b 4=Gate.cursor .zero b by cases b <;> rfl] at y
  exact y

theorem emit (b : Bool) (f : Bool → Tape) : Sends (dock b) (gap f) (dock b) (f b) :=
  cross 0 0 b rfl (Select.dispatch b f)

theorem preserve (b : Bool) (n : Nat) : Sends (dock b) (store n) (dock b) (zeros n) := by
  have x := cross (x:=base) (y:=base) 0 0 b rfl (out b)
  have y := cross (x:=base) (y:=base) 0 0 b rfl (back b)
  simpa only [List.nil_append,List.append_nil] using
    (x.join (Scale.copies (unit b) n)).join y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports
