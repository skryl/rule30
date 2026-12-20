import Rule30.BobbinRelayRailTwinStageReturn
import Rule30.BobbinRelayRailTwinBoot
import Rule30.BobbinRelayRailFifteenBranchPickFlipResetFeed

/-!
A repeated two-stage zero circuit needs only one ultimately periodic stock.
The stock is computed from the command parameters. It never consults the
count or the outcome of a test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace Cycle

variable {x y : Tape} {n : Nat}

theorem undo (h : ∀i<n,x i=y i) (p : Trace) :
    ∀i<n,Repeat.unscan p x i=Repeat.unscan p y i := by
  induction p generalizing x y with
  | nil => exact h
  | cons q p ih =>
    rw [Repeat.unscan,Repeat.unscan]
    apply ih
    intro i hi
    rw [send,send,sameCarry (l:=i+1) (x:=x) (y:=y) (fun j hj => h j (by omega))]

theorem copy (h : ∀i<n,x i=y i) (l : Nat) (w : Tape) (k : Nat) :
    ∀i<n,copies l w k x i=copies l w k y i := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [copies,copies]
    exact fun i hi => Flip.Reset.joinLocal ih _ _ i (by omega)

theorem localAt (a : Bool) (k j : Nat) (h : ∀i<n,x i=y i) :
    ∀i<n+1,plateIn a k j x i=plateIn a k j y i := by
  have u := copy (fillLocalMany h (Flip.Reset.pulses (baseline k j))) 3493 Turn.after j
  have v := Flip.Reset.joinLocal u Turn.enter 1254
  have t := undo (copy v 2932 record k) before
  exact fun i hi => Flip.Reset.joinLocal t (plate a) 44 i (by omega)

def finite (a : Bool) (k j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | i+1 => plateIn a k j (finite a k j i)

def material (a : Bool) (k j : Nat) : Tape := fun i => finite a k j (i+1) i

theorem stable (a : Bool) (k j d m i : Nat) (l : i<d) (h : d≤m) :
    finite a k j d i=finite a k j m i := by
  induction d generalizing m i with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m => exact localAt a k j (n:=d) (fun r hr => ih _ _ hr (by omega)) _ l

theorem expose (a : Bool) (k j : Nat) :
    material a k j=plateIn a k j (material a k j) := by
  funext i
  change finite a k j (i+1) i=_
  exact localAt a k j (n:=i) (fun r hr =>
    (stable a k j (r+1) i r (by omega) hr).symm) i (by omega)

theorem far (a : Bool) (k j : Nat) (s : Tape) (i : Nat) (l : 2*cost k j≤i) :
    plateIn a k j s (span k j+i)=steps s (cost k j) i := by
  let z := plateIn a k j s
  have v := Twin.boot z
  have u := (returnCounter (a:=a) (k:=k) (j:=j) (s:=s) v.1 v.2.2).2
  have r := Repeat.before (passes (Twin.start z) (cost k j)) (26+span k j) (cost k j)
  rw [cancel,u,Rec.split,v.2.2] at r
  have t := farFill (trace (Twin.start z) (26+span k j) (cost k j)) s i
  rw [size] at t
  exact (congrFun r i).trans (t l)

theorem periodic (a : Bool) (k j : Nat) :
    ∃m p,0<p ∧ m+p≤2^(span k j+2*cost k j) ∧ Repeats (material a k j) m p := by
  apply Rec.recurrence (by unfold span;omega)
  intro i hi
  exact (congrFun (expose a k j) _).trans (far _ _ _ _ i hi)

end Cycle

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
