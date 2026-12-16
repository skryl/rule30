import Rule30.QueueDialGaugeLap

/-! One spatial order test. The observer starts both westward scans at minus one, irrespective of the program, input, or pulse number. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def order (x y : Row) (b : Bool) :=
  ∃i k,seek (-1) x rail i ∧ seek (-1) y rail k ∧ b=decide (i<k)

def read (h : Nat) (x : Row) (b : Bool) :=
  ∃u v,laps h 4 u ∧ laps h 2 v ∧ order (frame x u) (frame x (u+v)) b

def pop (h : Nat) (x : Row) (b : Bool) (t : Nat) :=
  ∃u v d,laps h 4 u ∧ laps h 2 v ∧ order (frame x u) (frame x (u+v)) b ∧
    laps h (if b then 2 else 4) d ∧ t=u+v+d

def six (h : Nat) (x : Row) (b : Bool) := order (frame x (h*4)) (frame x (h*6)) b

theorem first (h : Nat) (x : Row) (b : Bool) : read h x b ↔ six h x b := by
  have e : h*4+h*2=h*6 := by omega
  constructor
  · rintro ⟨u,v,g,l,d⟩
    rw [(measured ..).mp g,(measured ..).mp l,e] at d;exact d
  exact fun d => ⟨_,_,(measured ..).mpr rfl,(measured ..).mpr rfl,by rw [e];exact d⟩

theorem chosen (h : Nat) (x : Row) (b : Bool) (t : Nat) :
    pop h x b t ↔ read h x b ∧ t=h*(10-2*b.toNat) := by
  have e : h*4+h*2+h*(if b then 2 else 4)=h*(10-2*b.toNat) := by
    cases b <;> simp <;> omega
  rw [←e]
  constructor
  · rintro ⟨u,v,d,g,l,y,k,rfl⟩
    exact ⟨⟨u,v,g,l,y⟩,by rw [(measured ..).mp g,(measured ..).mp l,(measured ..).mp k]⟩
  rintro ⟨⟨u,v,g,l,y⟩,rfl⟩
  exact ⟨u,v,_,g,l,y,(measured ..).mpr rfl,by rw [(measured ..).mp g,(measured ..).mp l]⟩

variable (p : CTS.Program) (w : Word) (j : Nat) (e : Bearing.level p w≤j+1)
include e

theorem witness (b : Bool) (v : Word) (i k : Int) :
    let q := unitClock p w
    let a := release (j+1) (b::v)
    let x := q.row (a+2^(j+1)*4)
    let y := q.row (a+2^(j+1)*6)
    (seek (-1) x rail i ↔ i=q.tap (Cursor.atFour j b)) ∧
    (seek (-1) y rail k ↔ k=q.tap (Cursor.atSix j b)) := by
  intro q a x y
  constructor
  · apply localize p w x _ (negative p w _ (by cases b <;> simp [Cursor.atFour] <;> omega))
    exact (Cursor.early q j v b _).mpr rfl
  apply localize p w y _ (negative p w _ (by cases b <;> simp [Cursor.atSix] <;> omega))
  exact (Cursor.late q j v b _).mpr rfl

theorem decision (b : Bool) (v : Word) (c : Bool) :
    read (2^(j+1)) ((unitClock p w).row (release (j+1) (b::v))) c ↔ c=b := by
  let q := unitClock p w
  rw [first,six,Gong.relative q rfl,Gong.relative q rfl,order]
  have f (i : Int) := (witness p w j e b v i 0).1
  have g (k : Int) := (witness p w j e b v 0 k).2
  have z : (unitClock p w).tap (j+3)<(unitClock p w).tap (j+2) := q.decrease (j+2)
  cases b <;> simp [q,f,g,Cursor.atFour,Cursor.atSix,z,Int.not_lt.mpr (Int.le_of_lt z)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
