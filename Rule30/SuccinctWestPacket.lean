import Rule30.SuccinctWestProfiles

/-! At one end of the 67-cell wave a seven-cell instruction moves
east at unit speed. Each 536-tick step updates f with a Toffoli
gate and incorporates its old value into g. The four control
sites and their periodic eastern supply are restored. -/
namespace Rule30.Succinct.West.Wave.Packet
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def data (u v r f g : Bool) : Nat :=
  g.toNat + 2*f.toNat + 4*u.toNat + 8*v.toNat + 16*r.toNat + 32*u.toNat

def result (u v f : Bool) := f ^^ (u && v)
def second (v r f g : Bool) := g ^^ f ^^ (!(v ^^ r))
def supply := pattern 4 3

def frame (u v r f g : Bool) := join 1 7 (data u v r f g) (word supply 0 1072)

theorem table : ∀u v r f g : Bool,
    evolve (frame u v r f g) 536 % 128 =
      data u v r (result u v f) (second v r f g) := by
  decide +kernel

def Holds (x : Row) (o : Int) (u v r f g : Bool) : Prop :=
  (∀i : Nat,i<7 → x (o+↑i)=(data u v r f g).testBit i) ∧
  (∀i : Nat,x (o+7+↑i)=supply ↑i)

variable {x : Row} {o : Int} {u v r f g : Bool}

theorem start (h : Holds x o u v r f g) (i : Nat) (l : i<1079) :
    (frame u v r f g).testBit i=x (o+↑i) := by
  by_cases b : i<7
  · have t := join_left (L:=1) (j:=0) (x:=data u v r f g)
      (y:=word supply 0 1072) (by decide) b
    simpa only [bit,Nat.one_mul,Nat.add_zero,frame,h.1 i b] using t
  have t := join_right (L:=1) (j:=0) (x:=data u v r f g)
    (y:=word supply 0 1072) (n:=7) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero,takeWord _ _ _ _ (show i-7<1072 by omega),
    Int.zero_add] at t
  rw [frame,t,show o+↑i=o+7+↑(i-7:Nat) by omega,h.2]

theorem drift (s : Int) (k : Nat) :
    run (pattern 4 s) (8*k)=pattern 4 (s+↑k) := by
  induction k with
  | zero => simp [Rule30.run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih]
    funext i
    rw [actual]
    unfold pattern
    rw [show s+↑k+(i+1)=s+↑(k+1:Nat)+i by omega]

attribute [local irreducible] Rule30.run

theorem further (h : Holds x o u v r f g) (i : Nat) :
    run x 536 (o+536+7+↑i)=supply ↑i := by
  let s : Int := 3-(o+7)
  have eq (j : Int) (a : o+7≤j) : x j=pattern 4 s j := by
    have w := h.2 (j-(o+7)).toNat
    rw [show o+7+↑(j-(o+7)).toNat=j by omega] at w
    rw [w,supply,pattern,pattern,show 3+↑(j-(o+7)).toNat=s+j by unfold s;omega]
  have e : run x 536 (o+536+7+↑i)=run (pattern 4 s) 536 (o+536+7+↑i) :=
    light_cone fun j l _ => eq j (by omega)
  have a := drift s 67
  rw [e,a,supply,pattern,pattern]
  change Barrier.blue.testBit (((s+67+(o+536+7+↑i))%67).toNat) =
    Barrier.blue.testBit ((((3:Int)+↑i)%67).toNat)
  congr 2
  unfold s
  omega

theorem step (h : Holds x o u v r f g) :
    Holds (run x 536) (o+536) u v r (result u v f) (second v r f g) := by
  refine ⟨fun i l => ?_,further h⟩
  have e := clock x o _ _ (start h) 536 i (by omega)
  have t := congrArg (fun w => Nat.testBit w i) (table u v r f g)
  change ((evolve _ _)%2^7).testBit i=_ at t
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,e] at t
  rw [show o+536+↑i=o+↑i+↑(536:Nat) by omega]
  exact t

end Rule30.Succinct.West.Wave.Packet
