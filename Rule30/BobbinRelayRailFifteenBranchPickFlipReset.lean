import Rule30.BobbinRelayRailFifteenBranchPickFlipLogic
import Rule30.BobbinRelayRailFifteenBranchPickFlipTape

/-!
A destructive zero test directly between two copies of the same
bit-controlled counter format. Six input rays adapt the two possible
inlets to the existing dispatch circuit. One of its live output cells
controls the starting bit of the next count, which starts at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def adapter : Tape := (0x18 : Nat).testBit
def stock (s : Tape) := Rec.concat adapter 6 (lookup (fill cold s))

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem adapt (h : At x n (line b i)) (w : Window x n 6 adapter) :
    inlet x (n+6)=Dispatch.incoming (i == 0) := by
  apply injective
  rw [←triple]
  cases i with
  | zero =>
    have y : At x n [hot,hot,hot] :=
      (At.take (a:=[hot,hot,hot]) (b:=(mark b).drop 3) h).1
    rw [w.sweep (k:=3) y]
    decide +kernel
  | succ i =>
    have y := (At.take (a:=[cold,hot,cold]) (b:=Pick.pulse.drop 3) (extra h).1).1
    rw [show (i+1==0)=false by simp,w.sweep (k:=3) y]
    decide +kernel

theorem transmit (h : At x n (line b i)) (e : drop x n=stock s) :
    Window (passes x 3) (n+6) 16 (Dispatch.written (i == 0)) ∧
    drop (passes x 3) (n+22)=bridge (fill cold s) := by
  have w : Window x n 6 adapter := fun j hj => (congrFun e j).trans (if_pos hj)
  exact Dispatch.generateFrom (adapt h w) (by rw [Rec.split,e,stock,Rec.tail];rfl)

theorem contact (h : At x n (line b i)) (e : drop x n=stock s) :
    passes x 3 (n+19)=(i == 0) :=
  ((transmit h e).1 13 (by decide)).trans (Dispatch.table _).2.1

theorem force (h : At x n (line b i)) (e : drop x n=stock s) (v : Bool) :
    let y := replace (passes x 3) (n+19) v
    At (passes y 1) (n+104) (line v 0) ∧ drop (passes y 1) (n+104)=s := by
  obtain ⟨a,c⟩ := transmit h e
  obtain ⟨t,u⟩ := crossZero (Dispatch.fromSignal a c v)
  obtain ⟨q,r⟩ := head t
  refine ⟨r,?_⟩
  rw [show n+104=n+6+16+82 by omega,passes,passes,handover,q,u,unpack]

theorem restart (h : At x n (line b i)) (e : drop x n=stock s) :
    At (passes x 4) (n+104) (line (i == 0) 0) ∧ drop (passes x 4) (n+104)=s := by
  have r : replace (passes x 3) (n+19) (i == 0)=passes x 3 := by
    funext j;rw [replace]
    split
    · subst j;exact (contact h e).symm
    rfl
  have a := force h e (i == 0)
  dsimp only at a
  rw [r] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
