import Rule30.BobbinRelayRailTwinStageSignalRun
import Rule30.BobbinRelayRailTwinStageCycleRun
import Rule30.BobbinRelayRailFifteenBranchPickFlipResetRead

/-!
A single stock exposes the generated contact at every return. The two
boot choices share the entire material. At the next date the new count
is zero or k, determined by the earlier contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000

theorem localAt (a : Bool) (k j : Nat) {x y : Tape} {n : Nat} (h : ∀i<n,x i=y i) :
    ∀i<n+1,plateIn a k j x i=plateIn a k j y i := by
  have u := Zero.Cycle.copy (fillLocalMany h (Flip.Reset.pulses (Zero.baseline k j)))
    3493 Turn.after j
  have v := Flip.Reset.joinLocal u Turn.enter 1254
  have t := Zero.Cycle.undo (Zero.Cycle.copy v 2932 record k) before
  have r := Flip.Reset.joinLocal t (bits a).testBit 44
  exact fun i hi => Flip.Reset.joinLocal (fillLocal r hot) (Nat.testBit 1) 2 i (by omega)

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

def initial (a b : Bool) (k j : Nat) := Rec.concat (Zero.Cycle.header b).testBit 26 (material a k j)
def port (k j r : Nat) := 26+span k j*r
def spent (k j r : Nat) := cost k j*r
def room (k j r : Nat) := port k j (r+1)+1
def clock (k j r : Nat) := date (room k j r) (spent k j r+1)
def site (k j r : Nat) : Int := ↑(clock k j r)-↑(port k j r)

theorem loop (a b : Bool) (k j r : Nat) :
    At (passes (initial a b k j) (spent k j r)) (port k j r) (Short.line (Zero.Cycle.count b k r)) ∧
    drop (passes (initial a b k j) (spent k j r)) (port k j r)=material a k j := by
  induction r with
  | zero =>
    have h : ∀i<26,initial a b k j i=(Zero.Cycle.header b).testBit i := fun i hi => if_pos hi
    refine ⟨(Profile.launch h _).trans ?_,Rec.tail _ _ _⟩
    rw [Zero.Cycle.count]
    cases b <;> decide +kernel
  | succ r ih =>
    have h := execute ih.1 (ih.2.trans (expose a k j))
    rw [show spent k j (r+1)=spent k j r+cost k j by unfold spent;rw [Nat.mul_succ],
      show port k j (r+1)=port k j r+span k j by unfold port;rw [Nat.mul_succ];omega,
      passes_add,Zero.Cycle.count]
    exact h

theorem common (a : Bool) (k j : Nat) :
    ∃m p,0<p ∧ ∀ b,Repeats (initial a b k j) m p := by
  let z := initial a false k j
  have v : drop z 26=material a k j := Rec.tail _ _ _
  have u : drop (passes z (cost k j)) (26+span k j)=material a k j := by
    have h := (loop a false k j 1).2
    rwa [spent,port,Nat.mul_one,Nat.mul_one] at h
  have g := Repeat.before (passes z (cost k j)) (26+span k j) (cost k j)
  rw [cancel,u,Rec.split,v] at g
  have eq (i : Nat) (hi : 2*cost k j≤i) :
      material a k j (span k j+i)=steps (material a k j) (cost k j) i := by
    have t := farFill (trace z (26+span k j) (cost k j)) (material a k j) i
    rw [size] at t
    exact (congrFun g i).trans (t hi)
  obtain ⟨m,p,hp,_,r⟩ := Rec.recurrence (by unfold span;omega) eq
  exact ⟨26+m,p,hp,fun b => joinRepeats r _ 26⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
