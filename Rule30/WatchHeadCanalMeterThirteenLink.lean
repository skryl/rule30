import Rule30.WatchHeadCanalMeterThirteenCycleSlots

/-! At phase 6, site +2 distinguishes two local arrival times.
These two words have no eastern guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Packet
open Two (Data)
open Compass.Pulse (Word)

def code (b : Bool) : Nat := if b then 0x13e else 0x13c
def wait (b : Bool) : Nat := if b then 5 else 18
def hold (b : Bool) : Nat := if b then 0 else 1
def Contact (x : Row) (b : Bool) := Lower x 0 6 ∧ Has x 1 9 (code b)
def toggle (y : Nat → Row) (j : Nat) (b : Bool) :=
  Cycle.applyAt y (Cycle.date j) 2 b

def read (x : Row) : Word :=
  if x (-3) then [] else if x 2 then Cycle.pair else Cycle.solo

def FirstUp (y : Nat → Row) (j : Nat) :=
  (∀i≤Cycle.date j,Lower (y i) 0 (11+i)) ∧
    (∀k<j,y (Cycle.date k) 2=false) ∧ Contact (y (Cycle.date j)) true

def bearing (n : Nat) : Int := 533*↑(n+1:Nat)
def lap (n : Nat) := 129*(n+1)
def distance (n : Nat) := 13*(n+1)-2
def entry (n : Nat) := 142+129*distance n
def base (p : Data) := 0x5bc56+32*p.1.toNat+512*p.2.toNat
def Start (x : Row) (b : Int) (p : Data) :=
  Lower x b 11 ∧ Has x (b+1) 19 (base p)
def source (n : Nat) (p : Data) := lay (bearing n) 11 (base p)

variable {x : Row} {y : Nat → Row} {b : Bool} {j : Nat}

theorem mounted (n : Nat) (p : Data) : Start (source n p) (bearing n) p :=
  ⟨lower _ _ _,fun _ _ => (upper _ _ _ _).symm⟩

theorem Contact.bit (h : Contact x b) : x 2=b :=
  (h.2 1 (by decide)).symm.trans (by cases b <;> decide)

theorem Contact.set (h : Contact x b) (c : Bool) : Contact (trial x 2 c) c := by
  have k : ∀i : Fin 9, (code c).testBit i.val=
      if i.val=1 then c else (code b).testBit i.val := by
    cases b <;> cases c <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro i;rw [trial,if_neg (by omega),h.1]
  intro i l
  simp only [trial,show (1:Int)+↑i=2 ↔ i=1 by omega,←h.2 i l]
  exact k ⟨i,l⟩

theorem Contact.tape (h : Contact x b) :
    read x=if b then Cycle.pair else Cycle.solo := by
  have u : x (-3)=false := h.1 3
  rw [read,u,h.bit];rfl

theorem FirstUp.first (h : FirstUp y j) :
    FirstAt (fun k => y (Cycle.date k) 2=true) j :=
  ⟨h.2.2.bit,fun _ l e => Bool.false_ne_true ((h.2.1 _ l).symm.trans e)⟩

theorem FirstUp.ordinary (h : FirstUp y j) :
    toggle y j true (Cycle.date j)=y (Cycle.date j) := by
  rw [toggle,Cycle.applyAt,splice.same,←h.2.2.bit,identity]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
