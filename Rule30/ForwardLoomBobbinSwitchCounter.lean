import Rule30.ForwardLoomBobbinSwitch
import Rule30.ForwardLoomBobbinCounter

/-! The generated X/Y slot launches a permanent array of incrementers
on false and exhausts the source on true. The array has no further
switch, and runs unedited forever after launch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Switch
open HiddenTile.Ivy.Fifo (Word line)
open Release (change)
open Gear.Ring (Pair Bank stage)
set_option Elab.async false

def machine (n : Nat) (w : Bank) (a : Bool) := install n (Gear.Counter.seed w) [] a

def clock (n : Nat) (w : Bank) (a : Bool) : Nat → Nat
  | 0 => start n (Gear.Counter.seed w) [] a
  | k+1 => clock n w a k+(Gear.Counter.work w+Gear.Ring.cost (stage k))

theorem exhaustion (n : Nat) (w : Bank) (a : Bool) :
    (∃k,line source (machine n w a) k=[]) ↔ change n a=true := by
  rw [machine,exit,picked]
  cases change n a
  · exact iff_of_false (fun ⟨k,e⟩ => Gear.Counter.live w k e) (by decide)
  exact iff_of_true ⟨0,rfl⟩ rfl

theorem stopped (n : Nat) (w : Bank) (a : Bool) (h : change n a=true) :
    line source (machine n w a) (clock n w a 0)=[] := by
  have e := (launch n (Gear.Counter.seed w) [] a).2
  rw [picked,h,if_pos rfl] at e
  exact e

theorem exhaustAt (n : Nat) (w : Bank) (a : Bool) (t : Nat) :
    line source (machine n w a) t=[] ↔ change n a=true ∧ clock n w a 0≤t := by
  constructor
  · intro h
    exact ⟨(exhaustion n w a).mp ⟨t,h⟩,Release.noEarly h (n+9)⟩
  rintro ⟨e,l⟩
  have r := blank _ _ (t-clock n w a 0) (stopped n w a e)
  rw [Nat.add_sub_of_le l] at r
  exact r

theorem running (n : Nat) (w : Bank) (a : Bool) (h : change n a=false) (k : Nat) :
    Gear.Counter.Visible (machine n w a) w (stage k) (clock n w a k) := by
  induction k with
  | zero =>
    have l : (Gear.Counter.seed w).length=Gear.Counter.start w := by
      rw [Gear.Counter.seed,List.length_append,Gear.Counter.bodySize,Gear.trailerSize]
      rfl
    have p := launch n (Gear.Counter.seed w) [] a
    dsimp only [picked] at p
    rw [h,if_neg (by decide),l] at p
    have f := Gear.Counter.beginRun w
    exact ⟨p.1.trans f.atPhase,p.2.trans f.atWord⟩
  | succ k ih => exact Gear.Counter.turn ih

theorem increment (n : Nat) (l r : Bank) (c : Pair) (a : Bool) (h : change n a=false)
    (k : Nat) :
    let w := l++c::r
    Gear.Counter.Reads (machine n w a) (clock n w a k) l (stage k) (Gear.Counter.value c k) ∧
    Gear.Counter.Reads (machine n w a) (clock n w a (k+1)) l (stage (k+1))
      (Gear.Counter.inc (Gear.Counter.value c k)) := by
  dsimp only
  rw [←Gear.Counter.value,←Gear.Counter.state,←Gear.Counter.state]
  exact ⟨Gear.Counter.observe (running _ _ _ h _),Gear.Counter.observe (running _ _ _ h _)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Switch
