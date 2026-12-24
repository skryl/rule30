import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetest

/-!
One fixed contact schedule for a given square of inputs. The fresh
bit then selects the rate of all further rear returns.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

def depth (m : Nat) := 845+180*m
def room (d m : Nat) := d+1791+1687*m
def event (d m : Nat) := date (room d m) (depth m)
def time (d m k r : Nat) := date (room d m+1+1687*k) (depth m+(1+(15*(11*k+r)+1)))
def port (m : Nat) := 6623+1687*m
def ray (m k : Nat) := 6707+1687*(m+k)
def sample (y : Row) (t q : Nat) := Rule30.run y t (↑t-↑q)

variable {x s : Tape} {n i j B m k r d : Nat} {a b : Bool}

theorem direct (x : Tape) (n t q : Nat) :
    sample (Double.config x n) t q=atTime x t (n+407+q) := by
  rw [sample,Double.translate]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

theorem rewind (x : Tape) (m : Nat) :
    passes (input x m) 3=passes x (depth m) ∧ output x m=passes x (depth m+1) := by
  rw [input,←passes_add,output,
    show 15*payment m+3=28+depth m by unfold payment depth;omega,
    show 15*payment m+4=28+(depth m+1) by unfold payment depth;omega,
    passes_add,passes_add (steps x 28),reverse_cancel]
  exact ⟨rfl,rfl⟩

theorem signal (p : Reread.Ready x n (B+i) j a (wire m s))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : n+7011≤d) :
    sample (Double.config x n) (event d m) (port m)=flag j m := by
  have h := contact p l v
  rw [passes_add,show passes (steps x 28) (15*payment m)=input x m from rfl,
    (rewind x m).1] at h
  rw [direct,event,show n+407+port m=cut n m+19 by unfold cut port;omega,
    observe _ _ _ _ (by unfold depth room;omega) (by unfold cut room;omega)]
  exact h

theorem read (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : n+7011≤d)
    (w : r≤gain j m k) :
    sample (Double.config x n) (time d m k r) (ray m k)=(r==gain j m k) := by
  have t := strip (repeated p l v k).1
  rw [show cut n m+104+1687*k=n+407+ray m k+1 by unfold cut ray;omega] at t
  have z : r≤k := by cases y : flag j m <;> simp [gain,y] at w <;> omega
  rw [direct,time,observe _ _ _ _ (by unfold room depth;omega) (by unfold ray room;omega),
    show depth m+(1+(15*(11*k+r)+1))=depth m+1+(15*(11*k+r)+1) by omega,
    passes_add,←(rewind x m).2,rear_sample (r:=11*k+r) t (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp

theorem later (d m k : Nat) (w : r≤k) :
    event d m<time d m k r := by
  have z (a b : Nat) : 2^a+b≤2^(a+b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := Nat.lt_two_pow_self (n:=a+b)
      rw [←Nat.add_assoc a b 1,Nat.pow_succ];omega
  have q := z (room d m+1) (1687*k)
  rw [Nat.pow_succ] at q
  have g := Nat.lt_two_pow_self (n:=room d m)
  have h : 1791≤room d m := by unfold room;omega
  have l : depth m≤room d m := by unfold depth room;omega
  unfold event time date
  omega

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
