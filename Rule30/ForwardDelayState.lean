import Rule30.ForwardDelayClock

/-!
The scene always denotes the current unedited orbit in the sensor's
coordinates. At a command boundary it is the physical launch viewed
after the address-dependent opening delay. The new sensor is one
ray below the last detected contact.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel install phase production)
open Pulse (Word)
open CTS (Program Config next)
open ForwardSlice (Device device)
open ForwardQueue (goal)

structure Rig where
  clock : Clock
  scene : Row

def Rig.sense (s : Rig) := read s.clock.front s.scene

def Rig.advance (s : Rig) (d : Device) (b : Bool) : Rig :=
  ⟨s.clock.next d b,frame s.sense.scene (s.clock.wait d b)⟩

def Rig.vote (s : Rig) : Option Nat → Bool
  | none => s.sense.value.isNone
  | some i => decide (s.clock.index=i) && (s.sense.value==some true)

def Active {p : Program} (v : Config p) (s : Rig) : Prop :=
  ∃ j i, v.phase=phase p j ∧ s.clock=shape p j v.tape ∧
    s.scene=view (install p j v.tape) (opening (beat p j)) i ∧
    (panel p).tap (j+1)≤i ∧ i≤0

theorem settle (p : Program) (j : Nat) (b : Bool) (w : Word) (i : Int) :
    frame (view (install p j (b::w)) (finish (beat p j)) i)
      ((shape p j (b::w)).wait (device p) b)=
      view (install p (j+3) (w++production p j b)) (opening (beat p (j+3))) i := by
  rw [along,waitTime,←Queue.result]
  funext n
  rw [view,view,Ruler.add]
  rfl

variable {p : Program} {v : Config p} {s : Rig}

theorem Active.head (h : Active v s) : s.sense.value=v.tape.head? := by
  obtain ⟨j,i,_,t,e,u,a⟩ := h
  have z := encounter p j v.tape u a
  dsimp only at z
  rw [Rig.sense,t,e,show (shape p j v.tape).front=beat p j from rfl,z]

theorem Active.index (h : Active v s) : s.clock.index=v.phase.val := by
  obtain ⟨j,_,t,e,_⟩ := h
  rw [t,e];rfl

theorem Active.detect (h : Active v s) (m : Option Nat) :
    s.vote m=true ↔ goal m v := by
  cases m with
  | none =>
    rw [Rig.vote,h.head,goal,CTS.halted]
    cases v.tape <;> simp
  | some i => simp [Rig.vote,h.head,h.index,goal]

theorem Active.moved (h : Active v s) {b : Bool} (g : s.sense.value=some b) :
    Active (next v) (s.advance (device p) b) := by
  rw [h.head] at g
  obtain ⟨j,i,t,e,u,a,l⟩ := h
  obtain ⟨turn,tape⟩ := v
  change turn=phase p j at t
  subst turn
  cases tape with
  | nil => contradiction
  | cons x w =>
    have x' : x=b := Option.some.inj g
    subst x
    change s.clock=shape p j (b::w) at e
    change s.scene=view (install p j (b::w)) (opening (beat p j)) i at u
    have z := encounter p j (b::w) a l
    dsimp only at z
    have m : next (Config.mk (phase p j) (b::w))=
        Config.mk (phase p (j+3)) (w++production p j b) := by
      have q := Queue.rotation p j
      cases b <;> simp [next,production] <;> exact Fin.ext q
    rw [m]
    refine ⟨j+3,(panel p).tap (j+2)-1,rfl,?_,?_,?_,?_⟩
    · rw [Rig.advance,e,grow]
    · rw [Rig.advance,Rig.sense,e,u]
      dsimp only
      rw [show (shape p j (b::w)).front=beat p j from rfl,z]
      exact settle ..
    · have := (panel p).decreasing (by omega : j+2<j+3+1)
      omega
    have := ForwardQueue.clearance p (j+2)
    omega

end Rule30.ForwardDelay
