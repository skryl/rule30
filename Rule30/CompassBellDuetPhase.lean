import Rule30.CompassBellHalfRecord
import Rule30.CompassQueueHalfRing

/-!
Retain the first record after a launch, so the colour comparison
qualifying that launch is complete. The earlier display returns in
full at a fixed delay inside the next 32-tick strobe interval. In
particular the same NOR at ray 9 can be sampled on every instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open HeadPilot (q live)
open Ruler (frame)
open Plan (Target)
open Pulse (Word)

structure Slot (p : Target) where
  phase : p.Phase
  odd : Bool
  deriving DecidableEq

variable {p : Target} {z j s : Nat} {w : Word}

def slot (p : Target) (j : Nat) : Slot p := ⟨phase p j,odd j⟩

def Slot.next (a : Slot p) : Slot p := ⟨p.inc a.phase,!a.odd⟩
def Slot.mark (a : Slot p) := decide (a.phase=p.mark)
def Slot.rule (a : Slot p) (b : Bool) := if b then p.prog.rules a.phase else []

theorem nextSlot (p : Target) (j : Nat) : (slot p j).next=slot p (j+1) := by
  rw [slot,Slot.next,slot,reverse]
  exact congrArg (fun i => Slot.mk i (!odd j)) (Fin.ext (rotation p j))

def delayed (p : Target) (z j : Nat) (w : Word) :=
  live (launch p z j w+unit j)

/-- The whole output is delivered before the following strobe. -/
def wait (o : Bool) := if o then 6 else 20
def screen (o : Bool) (x : Row) := frame x (wait o)
def sample (o : Bool) (x : Row) := gate (screen o x)
def bit (o : Bool) (x : Row) := screen o x 15
def emptyBit (o : Bool) (x : Row) := screen o x 2

theorem short (o : Bool) : wait o+1<32 := by cases o <;> decide

theorem physical (x : Row) (t : Nat) (o : Bool) :
    sample o (q.after x t)=atTime x (32*t+wait o) := by
  change gate (frame (frame x (32*t)) (wait o))=_
  rw [←Ruler.add,Bell.physical]

theorem upper (s j : Nat) (i : Int) (a : 0≤i) :
    screen (odd j) (live (s+unit j)) i=live s i := by
  have f := alternates j
  have e : (32*(s+unit j)+1+wait (odd j))%26=(32*s+1)%26 := by
    cases h : odd j <;> rw [h] at f <;> simp only [wait,sign,ite_true,
      Bool.false_eq_true,ite_false] at f ⊢ <;> omega
  rw [screen,live,←Ruler.add,live,HeadPilot.mod26 _ _ a,e,←HeadPilot.mod26 _ _ a]

theorem view (p : Target) (z j : Nat) (w : Word) :
    Display (screen (odd j) (delayed p z j w)) (armed p j) w.head? := by
  unfold Display
  simp only [delayed]
  have eq (i : Int) (h : 0≤i) :
      screen (odd j) (live (launch p z j w+unit j)) i=row p z j w i :=
    upper _ _ _ h
  rw [eq 2 (by decide),eq 4 (by decide),eq 15 (by decide),eq 29 (by decide),
    eq 24 (by decide),eq 9 (by decide),eq 10 (by decide),eq 11 (by decide)]
  exact display ..

theorem mark (p : Target) (z j : Nat) (w : Word) :
    sample (odd j) (delayed p z j w)=true ↔ phase p j=p.mark ∧ w.head?=some true := by
  rw [sample,evaluate (view ..),armed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

theorem head (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    bit (odd j) (delayed p z j (b::w))=b := by
  rw [bit,delayed,upper _ _ _ (by decide)]
  exact Bell.head ..

theorem empty (p : Target) (z j : Nat) (w : Word) :
    emptyBit (odd j) (delayed p z j w)=w.isEmpty := by
  rw [emptyBit,delayed,upper _ _ _ (by decide)]
  exact Bell.empty ..

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
