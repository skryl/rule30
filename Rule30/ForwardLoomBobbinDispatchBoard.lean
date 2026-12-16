import Rule30.ForwardLoomBobbinDispatchSource

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! Initial rows have one fixed 143-cell west and blank east.
Only the top marker site depends on the initial state. The clock
and distances depend only on the number of commands. -/

def board (q : Bool) (ops : List Op) : Row :=
  let j := start ops.length
  fun i => if i<j then setup (tempo ops.length) j ops i
    else if i<j+46 then (mark q).testBit (i-j).toNat
    else (0xc0881:Nat).testBit (i-j-46).toNat

theorem timed (q : Bool) (ops : List Op) :
    Timed (board q ops) (tempo ops.length) 0 (start ops.length) q ops := by
  apply onTime
  constructor
  · intro i h
    dsimp only [board]
    rw [if_neg (by omega),if_pos (by omega),show
      (start ops.length+↑i-start ops.length).toNat=i by omega]
  intro i h
  dsimp only [board]
  rw [if_pos h]

theorem controlPin (q : Bool) (ops : List Op) :
    board q ops (start ops.length+45)=q := by
  have a := (timed q ops).ready.marker.bit
  rwa [Ruler.origin] at a

theorem independent (ops : List Op) (i : Int) (h : i≠start ops.length+45) :
    board true ops i=board false ops i := by
  dsimp only [board]
  split
  · rfl
  split
  · have e : ∀v : Fin 45,(mark true).testBit v.val=(mark false).testBit v.val :=
      by decide +kernel
    exact e ⟨(i-start ops.length).toNat,by omega⟩
  rfl

theorem eastern (q : Bool) (ops : List Op) (i : Nat) :
    board q ops (start ops.length+46+↑i)=(0xc0881:Nat).testBit i := by
  dsimp only [board]
  rw [if_neg (by omega),if_neg (by omega),
    show (start ops.length+46+↑i-start ops.length-46).toNat=i by omega]

theorem east (q : Bool) (ops : List Op) (i : Int) (h : start ops.length+67≤i) :
    board q ops i=false := by
  dsimp only [board]
  rw [if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xc0881:Nat)<2^21)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem west (q : Bool) (ops : List Op) (i : Int)
    (h : i<142+72*↑(tempo ops.length)) :
    board q ops i=Flare.bit (47+(i-Flare.site 0)) :=
  (timed q ops).correct.1.west i h

def reports (x : Row) := Flare.rings x

theorem decision (q : Bool) (ops : List Op) :
    reports (board q ops) ↔ ∃t,line source (tape q ops) t=[] := by
  obtain ⟨a,b⟩ := (timed q ops).correct
  rw [reports,a.alarm,b,drains]

theorem negative (q : Bool) (ops : List Op) (a : ¬∃t,line source (tape q ops) t=[]) :
    ∀t,run (board q ops) t 2=Flare.Column.Heartbeat.pulse t := by
  obtain ⟨c,d⟩ := (timed q ops).correct
  rw [drains] at a
  exact (c.stable (d.trans (Bool.eq_false_iff.mpr a))).2.1

theorem positive (q : Bool) (ops : List Op) (a : ∃t,line source (tape q ops) t=[]) :
    let x := board q ops
    let t := Oscillator.delay (tempo ops.length)
    (∀i<t,run x i 2=Flare.Column.Heartbeat.pulse i) ∧ Flare.Column.Heartbeat.pulse t=true ∧
    run x t 2=false ∧ Flare.Column.Heartbeat.breaks x t ∧ Flare.first x (t+1) := by
  obtain ⟨c,d⟩ := (timed q ops).correct
  rw [drains] at a
  exact c.missing (d.trans a)

end Rule30.ForwardLoom.Bobbin.Dispatch
