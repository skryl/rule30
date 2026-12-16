import Rule30.DrumPitchLogicStream
import Rule30.DrumPitchLogicSupply
import Rule30.PentaCordBoard

/-! A single western program accepts arbitrary incoming bits at the
front pin. Before each receipt the pin is already low and the other
lane contains the computed XOR. No command depends on a later input. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

structure Control where
  alert : Bool
  choose : Nat → Query
  toggle : Bool

abbrev Plan := Nat → Control

def alter (t : Bool) : Update := fun u => mk false (xor (rear u) (front u && t))
def script (p : Plan) (n : Nat) : Supply.Script := fun j =>
  slot (p j).alert (p j).choose n (alter (p j).toggle)
def span (n : Nat) := 5*(n+6)
def seed (p : Plan) (n : Nat) : Row := fun i =>
  if i<5 then film (Supply.base (script p n)) i else false

def Stored (p : Plan) (n j : Nat) (x : Row) (r : Bool) :=
  ∀m,Held x (Supply.tape (script p n) j m) 20 (entry (mk false r))

def Armed (p : Plan) (n j : Nat) (x : Row) (r : Bool) :=
  ∀m,Ready x (Supply.tape (script p n) (j+1) m) (p j).alert (p j).choose n
    (alter (p j).toggle) (mk false r)

variable {p : Plan} {n j : Nat} {x : Row} {r : Bool}

theorem positive (p : Plan) (n j : Nat) : 0<(script p n j).length := by
  rw [script,sizeSlot]; omega

theorem Stored.arm (h : Stored p n j x r) : Armed p n j (film x) r :=
  fun m => enter (a:=(p j).alert) (q:=(p j).choose) (n:=n) (f:=alter (p j).toggle)
    (h (m+1))

theorem boot (p : Plan) (n : Nat) : Armed p n 0 (seed p n) false := by
  intro m
  have b := Supply.prepared _ (positive p n) (m+1)
  have t := Logic.gates 0
  change Held _ (slot (p 0).alert (p 0).choose n (alter (p 0).toggle) ++
    Supply.tape (script p n) 1 m) 20 (entry 0) at b
  rw [slot,List.append_assoc,t.1] at b
  have v := openGate (u:=0) b
  exact Door.free v.1 v.2 (y:=seed p n) (by intro i l; rw [seed,if_pos l])

theorem Armed.pins (h : Armed p n j x r) : x (-1)=false ∧ x 2=r := by
  have a := Door.pins (h 0)
  rw [(by decide : ∀s,front (mk false s)=false) r,(by decide : ∀s,rear (mk false s)=s) r] at a
  exact a

theorem Armed.accept (h : Armed p n j x r) (b : Bool) (m : Nat) :
    Ready (Cord.set x b) (Supply.tape (script p n) (j+1) m) (p j).alert (p j).choose n
      (alter (p j).toggle) (mk b r) := by
  have eq : Cord.set x b=patch x (mk b r) := by
    funext i
    rw [Cord.set,patch,EdgeTrain.put,EdgeTrain.put,
      (by decide : ∀b r,front (mk b r)=b) b r,(by decide : ∀b r,rear (mk b r)=r) b r]
    by_cases l : i=2
    · subst i; rw [if_neg (by decide : (2:Int)≠ -1),if_pos rfl,h.pins.2]
    rw [if_neg l]
  rw [eq]
  exact Door.write (h m) _

theorem Armed.store (h : Armed p n j x r) (b : Bool) :
    Stored p n (j+1) (stepBy (release (Cord.set x b)) (span n-1))
      (xor r (b && (p j).toggle)) := by
  intro m
  have a := (runSlot (h.accept b m)).1
  rw [(by decide : ∀t b r,alter t (mk b r)=mk false (xor r (b && t)))] at a
  exact a

theorem Armed.next (h : Armed p n j x r) (b : Bool) :
    Armed p n (j+1) (Tern.frame (Cord.set x b) (span n)) (xor r (b && (p j).toggle)) := by
  have a := (h.store b).arm
  rw [aligned,show 1+(span n-1)=span n by unfold span; omega] at a
  exact a

theorem Armed.read (h : Armed p n j x r) (b : Bool) (k : Nat) (l : k<n+6) :
    pair (Cord.set x b) k (decide (k=0) && report (p j).alert (mk b r))
      (test (mk b r) (sampleAt (p j).choose n k)) :=
  (runSlot (h.accept b 0)).2 k l

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
