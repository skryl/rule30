import Rule30.WatchHeadCanalMeterThirteenResult

/-! A stationary sender for the two-bit input of (1,1,ε,ε).
Both generated unary slots return to the input sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)

abbrev Data := Bool × Bool
def positive (p : Data) := p.1 && p.2
def index (p : Data) := p.1.toNat+2*p.2.toNat
def word (p : Data) := 0x56c56+32*p.1.toNat+512*p.2.toNat
def source (p : Data) := lay 0 11 (word p)
def Start (x : Row) (p : Data) := Lower x 0 11 ∧ Has x 1 19 (word p)

def input (x : Row) : Data := (x 6,x 10)
def first (x : Row) : Data := (!x 7,x 9)
def written (x : Row) : Data := (x 6,!x 10)
def mark (x : Row) := !x 6

def setFirst (x : Row) (p : Data) := trial (trial x 7 (!p.1)) 9 p.2
def setWrites (x : Row) (p : Data) := trial (trial x 6 p.1) 10 (!p.2)

def one (a : Bool) : Word := if a then [true] else []
def initial (p : Data) : Word := [p.1,p.2]
def next (p : Data) : Word := p.2::one p.1
def slots (p : Data) : Word := one p.1++one p.2

def program : CTS.Program := ⟨4,by decide,fun i => if i.val<2 then [true] else []⟩
def goal : Plan.Target := ⟨program,⟨3,by decide⟩,2,by decide,by decide⟩
def current (p : Data) := state program (initial p)
def marked (p : Data) := Halts CTS.next goal.marked (CTS.initial program (initial p))

def Recorded (y : Nat → Row) (p : Data) :=
  initial (input (y 0))=(current p 0).tape ∧
  next (first (y 1))=(current p 1).tape ∧
  slots (written (y 2))=(current p 2).tape ∧
  one (mark (y 8))=(current p 3).tape ∧
  (mark (y 8)=true ↔ goal.marked (current p 3))

variable (p : Data)

theorem exactMark (i : Nat) : goal.marked (current p i) ↔ positive p=true ∧ i=3 := by
  by_cases l : i<4
  · have h : ∀a b : Bool, ∀j : Fin 4,
        ((current (a,b) j.val).phase=goal.mark ∧
          (current (a,b) j.val).tape.head?=some true) ↔
          positive (a,b)=true ∧ j.val=3 := by decide +kernel
    exact h p.1 p.2 ⟨i,l⟩
  refine iff_of_false ?_ (fun e => by omega)
  rw [show i=4+(i-4) by omega,current,state,plus]
  apply Queue.silent (p:=goal)
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem tag : marked p ↔ positive p=true := by
  exact ⟨fun ⟨i,h⟩ => ((exactMark p i).mp h).1,fun h =>
    ⟨3,(exactMark p 3).mpr ⟨h,rfl⟩⟩⟩

theorem recorded {y : Nat → Row} (a : input (y 0)=p) (b : first (y 1)=p)
    (c : written (y 2)=p) (d : mark (y 8)=positive p) : Recorded y p := by
  rw [Recorded,a,b,c,d,exactMark]
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> exact ⟨rfl,rfl,rfl,rfl,⟨fun h => ⟨h,rfl⟩,And.left⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
