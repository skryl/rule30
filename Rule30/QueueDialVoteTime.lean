import Rule30.QueueDialVote

/-!
A single physical date for the whole cube. The odd multiplier
in the moving clock can depend on the input. The inverse strip
uses the same rank, height, coordinates and duration on all eight.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote

def duration (m : Nat) (v : Bits) := Binary.age (K m) (output v)-Binary.age 0 (tape m v)

def cube : List Bits :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]

def prod (m : Nat) : List Bits → Nat
  | [] => 1
  | v::xs => duration m v * prod m xs

def budget (m : Nat) := prod m cube
def date (m : Nat) := 2*budget m
def scale (m : Nat) (v : Bits) := budget m/duration m v

variable (m : Nat) (v : Bits)

theorem whenRead : Binary.elapsed machine (tape m v) (K m)=duration m v := by
  change Binary.age (K m) (state m v (K m)).tape-_=_
  rw [generated]
  rfl

theorem ages : Binary.age 0 (tape m v)+duration m v=Binary.age (K m) (output v) := by
  let q := { Crossing.liveClock with E:=Binary.age 0 (tape m v) }
  have a := (Binary.reaches (c:=q) (p:=machine) (w:=tape m v) (k:=K m)
    rfl (fun i l => here m v i (by omega))).2.1
  rw [whenRead] at a
  have f : Flare.Focus.Path.state machine (tape m v) (K m)=phase (output v) := generated m v
  rw [f] at a
  exact a

theorem odd : duration m v%2=1 := by
  have a := ages m v
  have q : 2∣Binary.age (K m) (output v) := by
    rw [Binary.age,K,show 12*m+8=12*m+7+1 by omega,Nat.pow_succ]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left ..) _
  have p := Nat.mod_eq_zero_of_dvd q
  rw [←a,Binary.age,Nat.pow_zero,Nat.one_mul] at p
  omega

theorem multiple : duration m v∣budget m := by
  have q : v∈cube := by rcases v with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
  unfold budget
  revert q
  induction cube with
  | nil => intro q;contradiction
  | cons y ys ih =>
    intro q
    rw [prod]
    rcases List.mem_cons.mp q with rfl|k
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_mul_left_of_dvd (ih k) _

theorem common : scale m v*duration m v=budget m :=
  Nat.div_mul_cancel (multiple m v)

theorem oddScale : scale m v%2=1 := by
  have a : budget m%2=1 := by
    unfold budget
    induction cube with
    | nil => rfl
    | cons w ys ih => rw [prod,Nat.mul_mod,odd,ih]
  have f := congrArg (fun i:Nat => i%2) (common m v)
  dsimp only at f
  rw [Nat.mul_mod,odd,Nat.mul_one,Nat.mod_mod,a] at f
  exact f

theorem late (l : 127≤m) : 1530≤j m := by unfold j K;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
