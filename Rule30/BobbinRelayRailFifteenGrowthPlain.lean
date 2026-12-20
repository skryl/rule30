import Rule30.BobbinRelayRailFifteenGrowthShift
import Rule30.BobbinRelayRailFifteenGrowthBits

/-!
Fifteen transfers through 42 rays add exactly two whole periods
and change the terminal bit. The profile is compared on the same
row and at the same inverse-scan depth throughout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

def part (j : Nat) := (Pick.pulse++Pick.pulse).drop (30-2*j)
def plate (j : Nat) : Tape := (Repeat.manyBits (part j) 0x3cbddbee1df).testBit

theorem phases : ∀ j : Fin 15,
    walk (part j.val) (plate j.val) 42 ++ lead=part (j.val+1) := by
  decide +kernel

theorem span (a : Trace) (u : Tape) (m : Nat) :
    (walk a u m).length=a.length := by
  have v (b : Trace) (c : Bool) : (cross b c).length=b.length := by
    induction b generalizing c with
    | nil => rfl
    | cons q b ih => rw [cross,List.length_cons,ih,List.length_cons]
  induction m with
  | zero => rfl
  | succ m ih => rw [walk,v,ih]

variable {x : Tape} {n i j : Nat} {b : Bool}

theorem one (l : j<15) (h : At x n (part j++Flip.line b i)) (w : Window x n 42 (plate j)) :
    At x (n+42) (part (j+1)++Flip.line (!b) i) := by
  have u : tile (part j)=plate j := Repeat.many_ok _ _
  have e := move h (u.symm ▸ w) rfl (span _ _ _)
  rw [←List.append_assoc,u,phases ⟨j,l⟩] at e
  exact e

def plain (i : Nat) := plate (i/42) (i%42)

theorem stream (l : j≤15) (h : At x n (Flip.line b i)) (w : Window x n 630 plain) :
    At x (n+42*j) (part j++Flip.line (Repeat.toggle b j) i) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show n+42*(j+1)=n+42*j+42 by omega,Repeat.toggle]
    apply one (by omega) (ih (by omega))
    intro t ht
    rw [Nat.add_assoc,w _ (by omega),plain,show (42*j+t)/42=j by omega,
      show (42*j+t)%42=t by omega]

theorem flip (h : At x n (Flip.line b i)) (w : Window x n 630 plain) :
    At x (n+630) (Flip.line (!b) (i+2)) := by
  have a := stream (j:=15) (by decide) h w
  cases b <;> exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
