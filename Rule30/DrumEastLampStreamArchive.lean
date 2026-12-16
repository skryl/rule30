import Rule30.DrumEastLampStreamBank

/-! On the rightmost ray of each fresh input the automaton computes
the input XOR the product of both older records. The same value enters
the active writer and returns to the pin and lamp two slots later. -/
namespace Rule30.DrumEast.Lamp.Stream.Archive
open Packet (Has evolve)
open DrumMirror.Rail (shifted)
open Recurrent (frame frame_add translate)
open Roll (atSame)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def program (s : Nat → Bool) (w : Nat → Nat) := compile .rear s w
def delay (f : Bool) := if f then 33 else 32

theorem taps : ∀a b c f,(evolve (hand a b c) (delay f)).testBit 11=xor (xor c f) (a && b) :=
  by decide +kernel

theorem measured {x : Row} {a b c : Bool} (h : Has x 0 720 (hand a b c)) (f : Bool) :
    run x (delay f) (delay f+11:Int)=xor (xor c f) (a && b) := by
  have u := h.after (m:=12) (delay f) (by cases f <;> decide)
  rw [Int.zero_add] at u
  exact (u 11 (by decide)).symm.trans (taps a b c f)

variable (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (tail : Row) (j : Nat)

def value (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (j : Nat) :=
  let q := state (program s w) a b j
  xor (s j) (q.1 && q.2)

def correction (s : Nat → Bool) (w : Nat → Nat) (j : Nat) := sign (prior (program s w) j)

def event (s : Nat → Bool) (w : Nat → Nat) (j : Nat) :=
  39*clock w j+delay (correction s w j)

theorem action :
    (program s w j).1=feed .rear (xor (s j) (correction s w j)) (correction s w j) := by
  rw [correction,program,priorCompiled]
  rfl

theorem origin : point (program s w) j=siteOf w j := by
  rw [point,siteOf,← programDates s w .rear,program]
  omega

theorem literal : row (program s w) a b tail (siteOf w j)=s j := by
  rw [← origin s,encoded _ _ _ _ _ (action s w j)]
  exact (show ∀x y : Bool,xor (xor x y) y=x by decide) _ _

theorem transition :
    let p := program s w
    state p a b (j+1)=((state p a b j).2,value s w a b j) := by
  dsimp only
  rw [state,action,show ∀c f,feed .rear c f=.parity c f by intros;rfl,effect,value]
  rw [show ∀x y : Bool,xor (xor x y) y=x by decide]

theorem admission :
    let p := program s w
    let q := state p a b j
    let x := frame (frame (base p a b tail) (3*phase p j)) 330
    Has x 0 720 (hand q.1 q.2 (xor (s j) (correction s w j))) := by
  have t := (active (program s w) a b tail j).openSlot 0
  rw [action,feedCode,List.append_assoc] at t
  exact (arrived t).2.2.data

/-- At 32 or 33 ticks after admission, the actual cell on the +1 ray
of the initial input contains the newly computed value. -/
theorem generated :
    let t := event s w j
    run (row (program s w) a b tail) t (siteOf w j+t)=value s w a b j := by
  have e := measured (admission s w a b tail j) (correction s w j)
  rw [show ∀x y : Bool,xor (xor x y) y=x by decide,← frame_add] at e
  unfold frame at e
  rw [translate,← run_add] at e
  dsimp only
  rw [row,shifted]
  apply Eq.trans _ e
  have t : phase (program s w) j+110=clock w j := programDates s w .rear j
  unfold event siteOf
  exact atSame (by omega) (by omega)

/-- Feed both older records into the next computed write. The readout
of B intervenes between the admission and the return of this result. -/
theorem activeReturn :
    let p := program s w
    let x := row p a b tail
    let k := phase p j
    let d := x (siteOf w j)
    let u := Penta.Tern.lamp x (k+17)
    let v := Penta.Tern.pin x (phase p (j+1)+15)
    let t := event s w j
    let z := run x t (siteOf w j+t)
    d=s j ∧ z=xor d (u && v) ∧
    cell x (k+193) 517=z ∧ cell x (k+220) 518=z ∧
    Penta.Tern.pin x (phase p (j+2)+15)=z ∧ Penta.Tern.lamp x (phase p (j+2)+17)=z := by
  let p := program s w
  have t := feedback p a b tail j
  dsimp only at t
  rw [action,show ∀c f,feed .rear c f=.parity c f by intros;rfl,effect,
    show ∀x y : Bool,xor (xor x y) y=x by decide,lamp] at t
  have l := (lamp p a b tail (j+2)).trans (pin p a b tail (j+2)).symm
  dsimp only
  rw [literal,generated,lamp,t.2.2.1]
  exact ⟨rfl,rfl,t.1,t.2.1,t.2.2.2,l.trans t.2.2.2⟩

/-- The two outputs have a common cause. Replacing only the admission
pin with the code for d changes both by the same amount. -/
theorem replace (d : Bool) :
    let p := program s w
    let k := phase p j+110
    let z := xor d ((state p a b j).1 && (state p a b j).2)
    let f := correction s w j
    let y := changed (row p a b tail) k (xor d f)
    run y (delay f) (-1-18*(k:Int)+delay f)=z ∧
    run y 3237 (-12-18*((phase p j:Int)+193)+517)=z ∧
    laterPin y k (phase p (j+1)+15)=(state p a b j).2 ∧
    laterPin y k (phase p (j+2)+15)=z := by
  let p := program s w
  let f := correction s w j
  have t := replacePin p a b tail j (action s w j) (xor d f)
  dsimp only at t
  rw [show ∀f a b v,output .rear f a b (xor v f)=xor v (a && b) by decide] at t
  refine ⟨?_,t⟩
  have h := DrumMirror.replace (admission s w a b tail j) 11 (xor d f)
  rw [change] at h
  have e := measured h f
  rw [show ∀x y : Bool,xor (xor x y) y=x by decide,
    show (0+↑(11:Nat):Int)=11 by rfl,intervention,shifted] at e
  exact Eq.trans (atSame rfl (by unfold f;omega)) e

end Rule30.DrumEast.Lamp.Stream.Archive
