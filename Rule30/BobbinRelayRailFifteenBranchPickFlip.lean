import Rule30.BobbinRelayRailFifteenBranchPickShort

/-!
One more trit at the far end of the short marker stores an
independent bit. Both bit choices have the same rotated pulse
and the same cold leading trit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

def mark (b : Bool) : Trace := Short.mark ++ [if b then cold else hot]
def line (b : Bool) : Nat → Trace
  | 0 => mark b
  | i+1 => pulse ++ line b i

def incoming (b : Bool) (i : Nat) := cold :: line b i

variable {x : Tape} {n i : Nat} {b : Bool}

theorem extra (h : At x n (line b (i+1))) :
    At x n pulse ∧ At (passes x 15) n (line b i) :=
  At.take (a:=pulse) (b:=line b i) h

theorem head (h : At x n (incoming b i)) :
    state x n=cold ∧ At (passes x 1) n (line b i) :=
  List.cons.inj h

theorem common (b : Bool) (i : Nat) :
    line b i=Short.line i ++ [if b then cold else hot] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [line,Short.line,ih,List.append_assoc]

theorem length (i : Nat) : (Short.line i).length=15*i+14 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Short.line,List.length_append,ih,show pulse.length=15 from rfl]
    omega

theorem prefixShared (h : At x n (incoming b i)) : At x n (Short.incoming false i) := by
  rw [incoming,common] at h
  exact (At.take (a:=Short.incoming false i) (b:=[if b then cold else hot]) h).1

theorem bit (h : At x (n+1) (incoming b i)) : passes x (15*i+16) n=(!b) := by
  rw [incoming,common] at h
  have a := (At.take (a:=Short.incoming false i) (b:=[if b then cold else hot]) h).2
  have z : (Short.incoming false i).length=15*i+15 := by
    rw [Short.incoming,List.length_cons,length]
  rw [z] at a
  rw [show 15*i+16=15*i+15+1 by omega,passes_add]
  change (state (passes x (15*i+15)) (n+1)).bit=_
  rw [(List.cons.inj a).1]
  cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
