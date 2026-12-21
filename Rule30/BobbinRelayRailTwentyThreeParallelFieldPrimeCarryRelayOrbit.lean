import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayView

/-!
The first generated control cell acts on each independent inhibit record.
We first prove the response on the ordinary orbit. A second experiment
edits that single cell once and propagates the consequences indefinitely.
The control alternates without depending on earlier inhibit values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j t : Nat} {b d : Bool} {v : Nat → Row} {z : Int}

structure Effect (v : Nat → Row) (t : Nat) (z : Int) (b d : Bool) : Prop where
  raw : v (t+303) (z-126)=enabled b d
  signal : Pulse v (t+300) (z-117) ↔ enabled b d=true
  label : View v (t+360) (z-143) (pattern (branch b d))

theorem Loaded.perform (hn : 2≤n) (h : Loaded x (n+240) b a i s)
    (f : Frames v (t+168) x) (hz : (t:Int)-↑n=z) :
    Effect v t z b (a i) := by
  have q := ((f.next 132).view (by omega : 2≤n+240+190) _).mpr
    (Loaded.command (by omega) h)
  rw [show t+168+132=t+300 by omega,show (↑(t+300:Nat):Int)-↑(n+240+190:Nat)+1=z-129 by omega] at q
  have r := q.pulse
  rw [show t+300+3=t+303 by omega,show z-129+3=z-126 by omega,show z-129+12=z-117 by omega] at r
  refine ⟨r.1,r.2,?_⟩
  have s := ((f.next 192).view (by omega : 2≤n+240+264) _).mpr
    (Loaded.marker (by omega) h).future
  rw [show t+168+192=t+360 by omega,show (↑(t+360:Nat):Int)-↑(n+240+264:Nat)+1=z-143 by omega] at s
  exact s

theorem Loaded.execute (hn : 2≤n) (h : Loaded x (n+240) b a i)
    (f : Frames v (t+168) x) (hz : (t:Int)-↑n=z) (j : Nat) :
    Effect v (t+528*j) (z-216*↑j) (phase b j) (a (i+j)) := by
  have l := Loaded.repeat (by omega) h j
  have m := f.next (528*j)
  rw [show n+240+744*j=n+744*j+240 by omega] at l
  rw [show t+168+528*j=t+528*j+168 by omega] at m
  exact Loaded.perform (by omega) l m (by omega)

theorem Ready.read (h : Ready x n b a i) (f : Frames v t x) (hz : (t:Int)-↑n=z) :
    v (t+9) (z-1)=b := by
  rw [show z-1=↑(t+9:Nat)-↑(n+10:Nat) by omega,f]
  exact h.bit

namespace Start
open Rule30.Complexity
open Positive (Plan Pin)
variable {α : Type}

theorem rayRoom (a : α → Bool) (u : Tally.Program α) : 2≤ray (wall u) (count a u) := by
  have l := room u
  unfold ray
  omega

theorem frames (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Frames (Rule30.run (board a u p)) (origin a u) (steps (seed a u p) (2+origin a u)) := by
  rw [steps_add]
  exact natural _ _

theorem control (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Rule30.run (board a u p) (origin a u+9) (site a u-1)=parity (Tally.total a u/18) :=
  (arrive a u p).read (frames a u p) (date a u).2

/-- One unmodified orbit, including the infinite continuation after the
last nonconstant record. -/
theorem run (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    Effect (Rule30.run (board a u p)) (origin a u+528*j) (site a u-216*↑j)
      (phase (parity (Tally.total a u/18)) j) (Positive.load a (lookup p (Tally.total a u/18+j))) := by
  rw [←selected a u p j]
  exact Loaded.execute (rayRoom a u) (Ready.load (rayRoom a u) (arrive a u p))
    ((frames a u p).next 168) (date a u).2 j

/-- A diagnostic orbit with a single change at the first control cell. -/
theorem force (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) (b : Bool) :
    Effect (changed (Rule30.run (board a u p)) (origin a u+9) (site a u-1) b)
      (origin a u+528*j) (site a u-216*↑j)
      (phase b j) (Positive.load a (lookup p (Tally.total a u/18+j))) := by
  have h := (arrive a u p).force (rayRoom a u) b
  have d := (date a u).2
  have f := (edit (steps (seed a u p) 2) (origin a u+9) (ray (wall u) (count a u)) b).next 159
  rw [show (↑(origin a u+9:Nat):Int)-↑(ray (wall u) (count a u)+10:Nat)=site a u-1 by omega,
    show origin a u+9+159=origin a u+168 by omega,
    steps_add _ (origin a u) 9,←steps_add _ 2 (origin a u)] at f
  rw [←selected a u p j]
  exact Loaded.execute (rayRoom a u) h f d j

/-- With the inhibit low, reversing the control cell reverses every
corresponding later pulse. A high inhibit suppresses either control. -/
theorem acts (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    let v := Rule30.run (board a u p)
    let e := changed v (origin a u+9) (site a u-1) (!v (origin a u+9) (site a u-1))
    let T := origin a u+528*j+300
    let z := site a u-216*↑j-117
    let d := Positive.load a (lookup p (Tally.total a u/18+j))
    (Pulse e T z ↔ d=false ∧ ¬Pulse v T z) ∧
    (Pulse v T z ↔ d=false ∧ ¬Pulse e T z) := by
  dsimp only
  rw [control,(force a u p j _).signal,(run a u p j).signal]
  unfold enabled phase
  cases parity (Tally.total a u/18) <;> cases parity j <;>
    cases Positive.load a (lookup p (Tally.total a u/18+j)) <;> decide

end Start

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
