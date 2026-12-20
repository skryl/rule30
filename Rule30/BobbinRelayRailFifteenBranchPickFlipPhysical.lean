import Rule30.BobbinRelayRailFifteenBranchPickFlipStream
import Rule30.BobbinRelayRailFifteenGrowthDiverge

/-!
Scheduled moving-ray readouts. The zero test date depends only
on the step number. The last trit stores the controller state,
so its date also depends on the counter. These observations are
external to the physical updates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def size (j : Nat) := cut 44 j+500
def clock (j r : Nat) := 2+date (size j) (1+465*j+r)
def site (j r : Nat) : Int := ↑(clock j r)-↑(cut 44 j-1:Nat)
def sample (b : Bool) (f : Program) (j r : Nat) :=
  run (row (seed b f)) (clock j r) (site j r)
def diagnostic (b v : Bool) (f : Program) (j r : Nat) :=
  run (trial b f v) (clock j r-2) (site j r)

variable {f : Program} {n i j r : Nat} {b v : Bool} {x : Tape}

theorem last (h : At x (n+1) (line b i)) : passes x (15*i+15) n=(!b) := by
  rw [Flip.common] at h
  have a := (At.take (a:=Short.line i) (b:=[if b then cold else hot]) h).2
  rw [Flip.length] at a
  rw [show 15*i+15=15*i+14+1 by omega,passes_add]
  change (RingScan.state (passes x (15*i+14)) (n+1)).bit=_
  rw [(List.cons.inj a).1]
  cases b <;> rfl

theorem read (b : Bool) (f : Program) (l : r≤15*j+15) :
    sample b f j r=passes (passes (origin b f) (1+465*j)) r (cut 44 j-1) := by
  have e : sample b f j r=atTime (seed b f) (clock j r) (cut 44 j-1) := by
    simp only [sample,site,atTime,Cascade.frame,Int.zero_add]
  rw [e]
  rw [run_eq,clock,steps_add,←run_eq (seed b f) 2,launch,←run_eq,
    observe _ _ _ _ (by unfold size cut;omega) (by unfold size;omega),passes_add]

theorem counter (ok : valid f (b,0) j) (l : r≤(state f (b,0) j).2) :
    sample b f j (15*r+1)=((state f (b,0) j).2==r) := by
  have a := (runAll ok).current
  rw [show cut 44 j=cut 44 j-1+1 by unfold cut;omega] at a
  have z : (state f (b,0) j).2≤j := by simpa using bound f (b,0) j
  exact (read b f (by omega)).trans (Short.Growth.Shift.readAt a l)

theorem zero (ok : valid f (b,0) j) :
    sample b f j 1=((state f (b,0) j).2==0) :=
  counter ok (Nat.zero_le _)

theorem control (ok : valid f (b,0) j) :
    sample b f j (15*(state f (b,0) j).2+15)=(!(state f (b,0) j).1) := by
  have a := (runAll ok).current
  rw [show cut 44 j=cut 44 j-1+1 by unfold cut;omega] at a
  have z : (state f (b,0) j).2≤j := by simpa using bound f (b,0) j
  exact (read b f (by omega)).trans (last a)

theorem redirect (b v : Bool) (f : Program) (j r : Nat) :
    diagnostic b v f j r=sample v f j r := by
  rw [diagnostic,copied,Nat.add_sub_of_le (show 2≤clock j r by unfold clock;omega)]
  rfl

theorem changed (b : Bool) (ok : valid f (v,0) j) :
    diagnostic b v f j 1=((state f (v,0) j).2==0) ∧
    diagnostic b v f j (15*(state f (v,0) j).2+15)=(!(state f (v,0) j).1) := by
  rw [redirect,redirect]
  exact ⟨zero ok,control ok⟩

theorem order (j r s : Nat) (l : s≤15*(j+1)+15) :
    clock j r<clock (j+1) s := by
  have e := (Rec.elapsed (fun _ => false) (size j) (size (j+1))
    (1+465*j) (465+s) 0 (by unfold size cut;omega) (by unfold size cut;omega)
    (by unfold size;omega)).1
  rw [show 1+465*j+(465+s)=1+465*(j+1)+s by omega] at e
  have a : date (size j) (1+465*j+r)≤date (size j) (1+465*j) := by unfold date;omega
  unfold clock
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
