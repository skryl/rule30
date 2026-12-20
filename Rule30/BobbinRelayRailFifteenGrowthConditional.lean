import Rule30.BobbinRelayRailFifteenGrowthPlain
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycle

/-!
Two conditional additions in a vertical profile. A 917-ray record
adds six or seven pulses and complements the bit.
A 1547-ray record keeps the bit and adds eight or nine. In particular
the two trajectories can have arbitrarily different counts at equal
cuts of an identical repeating program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def align (w : Tape) := Rec.concat w 833 pair
def conditional := align Flip.Cycle.plate
def retain := Rec.concat conditional 917 plain
def amount (b : Bool) := 8+(!b).toNat

variable {x p : Tape} {n i g : Nat} {a b : Bool}

theorem finish (w : Window x n 917 (align p))
    (t : Window x n 833 p → At x (n+833) (e11++Flip.line a g)) :
    At x (n+917) (Flip.line a (g+1)) := by
  have r : Window x n 833 p := fun j hj => (w j (by omega)).trans (if_pos hj)
  have s : Window x (n+833) 84 pair := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),align,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  exact aligned (t r) s

theorem accumulate (h : At x n (Flip.line b i)) (w : Window x n 917 conditional) :
    At x (n+917) (Flip.line (!b) (i+6+(!b).toNat)) := by
  rw [show i+6+(!b).toNat=i+5+(!b).toNat+1 by omega]
  exact finish w (Flip.Cycle.across h)

theorem addAgain (h : At x n (Flip.line b i)) (w : Window x n 1547 retain) :
    At x (n+1547) (Flip.line b (i+amount b)) := by
  have r : Window x n 917 conditional := fun j hj => (w j (by omega)).trans (if_pos hj)
  have s : Window x (n+917) 630 plain := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),retain,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  have a := flip (accumulate h r) s
  rw [Bool.not_not,show i+6+(!b).toNat+2=i+amount b by unfold amount;omega] at a
  exact a

def roll (j : Nat) := retain (j%1547)

theorem repeated (h : At x n (Flip.line b i)) (w : drop x n=roll) (k : Nat) :
    At x (n+1547*k) (Flip.line b (i+amount b*k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show n+1547*(k+1)=n+1547*k+1547 by omega,Nat.mul_succ,←Nat.add_assoc]
    apply addAgain ih
    intro j hj
    rw [Nat.add_assoc]
    exact (congrFun w (1547*k+j)).trans
      (congrArg retain (show (1547*k+j)%1547=j by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
