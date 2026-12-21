import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionOrbit

/-!
The periodic suffix supplies infinitely many instructions. Once the
finite program is over, its final control selects growth or holding.
In particular, with no intervening instructions the generated zero
decision sets this mode on the original orbit forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion.Input
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def increase (b : Bool) (k : Nat) := if b then 0 else k

theorem always (i : Nat) (b d : Bool) : grow.allowed i b d := by
  cases b <;> simp [Flow.Op.allowed,grow] <;> omega

theorem adjust (r : Cursor) (d : Bool) :
    r.next grow d=⟨r.count+increase r.bit 1,r.bit⟩ := by
  obtain ⟨i,b⟩ := r
  cases b <;> simp [Cursor.next,Flow.Op.update,grow,increase] <;> omega

theorem stock (w : Program α) (j : Nat) (l : w.length≤j) : code w j=grow := by
  rw [code,outside _ _ l]

theorem legal (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (h : safe a u p w w.length) (k : Nat) : safe a u p w k := by
  intro j l
  by_cases e : j<w.length
  · exact h j e
  rw [stock w j (Nat.le_of_not_gt e)]
  exact always _ _ _

theorem growth (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (k : Nat) :
    let r := value a u p w w.length
    value a u p w (w.length+k)=⟨r.count+increase r.bit k,r.bit⟩ := by
  intro r
  induction k with
  | zero => simp [increase,r]
  | succ k ih =>
    have e : value a u p w (w.length+(k+1))=
        (value a u p w (w.length+k)).next (code w (w.length+k)) (data a w (w.length+k)) := by
      rw [←Nat.add_assoc,value,state]
      rfl
    rw [e,stock w _ (by omega),adjust,ih]
    simp only [increase]
    split <;> simp [Nat.add_assoc]

theorem autonomous (a : α → Bool) (u : Tally.Program α) (p : Plan α) (k : Nat) :
    let b := decide (Flag.score a u p=0)
    LiveAt (steps (steps (seed a u p []) 2) (tick u p k)) (Flag.wall u p+5850*k)
      ⟨increase b k,b⟩ (code ([] : Program α)) (data a []) k := by
  have h : safe a u p [] 0 := fun _ e => False.elim (by omega)
  have q := run a u p [] k (legal a u p [] h k)
  have g := growth a u p [] k
  simp only [List.length_nil,Nat.zero_add] at g
  rw [g] at q
  have z : (value a u p [] 0).count=0 := rfl
  rw [z,Nat.zero_add] at q
  exact q

theorem report (a : α → Bool) (u : Tally.Program α) (p : Plan α) (k : Nat) :
    let v := Rule30.run (board a u p [])
    v (tick u p (k+1)+2499) (site u p (k+1)-1049)=decide (Flag.score a u p=0) := by
  have h := (autonomous a u p (k+1)).zero (by unfold Flag.wall;omega)
    (natural _ _) (atRay u p (k+1))
  refine h.trans ?_
  cases e : decide (Flag.score a u p=0) <;> simp [increase]

end Field.Pair.Prime.SixPulse.Command.Motion.Input
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
