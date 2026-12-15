import Rule30.ForwardLoomRecallPair
namespace Rule30.ForwardLoom.Recall
open Watched.Control.Motion.Vault.Ray (readout walk hop)

def check : Nat → Nat → Nat → Bool
  | x,y,0 => decide (readout x 0≠readout y 0)
  | x,y,n+1 => decide (readout x 0=readout y 0) &&
    check (hop x) (hop y) n

theorem moved (x n : Nat) : readout x (n+1)=readout (hop x) n := by
  have h : walk x (n+1)=walk (hop x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [walk,ih];rfl
  rw [readout,h,readout]

theorem checked {x y n : Nat} (e : check x y n=true) : Probe.Split x y n := by
  induction n generalizing x y with
  | zero => exact ⟨by intro i h;omega,of_decide_eq_true e⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at e
    have f := ih e.2
    refine ⟨?_,by rw [moved,moved];exact f.2⟩
    rintro (_|i) l
    · exact e.1
    rw [moved,moved]
    exact f.1 _ (by omega)

def readKey (a d k : Nat) (b : Bool) := awake (data a d b) k
def test (a d k r : Nat) := check (readKey a d k true) (readKey a d k false) r
def depth (a d k r : Nat) := delay (data a d true) (data a d false) k r
def startTime (a d k : Nat) := 20*groups a d+k
def date (a d k r : Nat) := startTime a d k+depth a d k r
def checkRail (a d k r : Nat) := rail (data a d true) (data a d false) k r
def board (a d k r : Nat) (b : Bool) := fromTape (data a d b) k (checkRail a d k r)

end Rule30.ForwardLoom.Recall
