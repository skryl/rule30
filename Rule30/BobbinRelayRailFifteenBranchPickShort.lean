import Rule30.BobbinRelayRailFifteenBranchPickRaw

/-!
An alternate marker for the same one-trit front control.
This fourteen-trit marker is compatible with a short growth loop.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

def mark : Trace := [hot,hot,hot,warm,cold,hot,hot,warm,cold,hot,cold,hot,cold,cold]
def line : Nat → Trace
  | 0 => mark
  | i+1 => pulse ++ line i

def incoming (b : Bool) (i : Nat) := control b :: line i

theorem extra {x : Tape} {n i : Nat} (h : At x n (line (i+1))) :
    At x n pulse ∧ At (passes x 15) n (line i) :=
  At.take (a:=pulse) (b:=line i) h

theorem head {x : Tape} {n i : Nat} {b : Bool} (h : At x n (incoming b i)) :
    state x n=control b ∧ At (passes x 1) n (line i) :=
  List.cons.inj h

theorem wire {x : Tape} {n i : Nat} {b : Bool} (h : At x (n+1) (incoming b i)) :
    passes x 1 n=b := by
  change (state x (n+1)).bit=b
  rw [(head h).1];cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
