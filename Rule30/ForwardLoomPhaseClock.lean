import Rule30.ForwardLoomPhaseGeometry

/-! Literal loading on a single length-dependent reference.
Every tape keeps the same strobe period and raw origin label. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock raw)
open Focus.Path (seed)

variable {p : CTS.Program} (s : Layout p) (h e : Nat)

def fromPhase := clock s.east s.west s.ticks
  (Focus.age (Focus.age (seed p) h) e) (s.address+1) (Focus.power (raw p))

theorem onPhase : (s.fromPhase h e).x=s.start (h+e) := by
  change panel s.east s.west s.ticks (Focus.age (Focus.age (seed p) h) e) (s.address+1)=_
  unfold start line panel feed shift
  rw [Focus.location,Focus.location,Focus.location]
  have f : (Focus.age (Focus.age (seed p) h) e).x=(Focus.age (seed p) (h+e)).x :=
    Focus.aged _ _ _
  rw [f]
  rfl

theorem phaseLoaded : (s.fromPhase h e).Loaded p :=
  (tableFixed s.east s.west s.ticks (Focus.age (Focus.age (seed p) h) e) (s.address+1)
    (Focus.power (raw p)) _).trans
      (Focus.agedLoaded _ _ (Focus.agedLoaded _ _ (Focus.literal p)))

theorem phasePosition : (s.fromPhase h e).tap (s.address+1)+↑s.ticks=s.tap := by
  rw [fromPhase,selected,origin,Int.sub_add_cancel]
  rfl

end Rule30.ForwardLoom.Duel.Layout

namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Focus.Path (seed elapsed state)
open ForwardLoom.Duel (Layout)
open Duel (raw address)

def clock (m n : Nat) (b : Bool) :=
  (plan m n).fromPhase (shift (Duel.size m n)) (launch 0 (raw m n b))
def opening (m n : Nat) (b : Bool) := run (start m n b) (ticks (Duel.size m n))

variable (m n : Nat) (b : Bool)

theorem active : start m n b=(clock m n b).x := by
  rw [installed,clock,Layout.onPhase]

theorem calibrated :
    (clock m n b).P=2^28 ∧ (clock m n b).E=launch 0 (raw m n b) ∧
      (clock m n b).Loaded program :=
  ⟨rfl,rfl,Layout.phaseLoaded ..⟩

theorem entry (i : Int) (l : (plan m n).tap-↑(ticks (Duel.size m n))≤i) :
    start m n b i=(basis (Duel.size m n)).row (launch 0 (raw m n b)) (i+(plan m n).offset) := by
  rw [installed,basis,Focus.aged]
  exact Layout.initial _ _ _ l

theorem position : (clock m n b).tap (address (Duel.size m n)+1)+↑(ticks (Duel.size m n))=
    (plan m n).tap := Layout.phasePosition ..

theorem seen : opening m n b (plan m n).tap=
    (clock m n b).row (age (Duel.size m n)) ((clock m n b).tap (address (Duel.size m n)+1)) := by
  rw [Clock.row,Ruler.frame,
    show (clock m n b).P*age (Duel.size m n)=ticks (Duel.size m n) from rfl,
    position,opening,active]

theorem input : opening m n b (plan m n).tap=
    (basis (Duel.size m n)).row (launch 0 (raw m n b)+age (Duel.size m n))
      ((basis (Duel.size m n)).tap (address (Duel.size m n)+1)) := by
  rw [opening,installed,basis,Focus.aged,Focus.location,←Nat.add_assoc]
  exact Layout.real (plan m n) _

theorem moving (i : Nat) (h : Focus.Path.live program (raw m n b) (i+1)) :
    let c := clock m n b
    let z := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (z+t) :=
  Focus.Path.move (calibrated m n b).2.2 rfl h

end Rule30.SparseTag.Tuned
