import Rule30.BobbinRelayRailCountSeed

/-!
Exact count and zero-test samples after any admissible numbers of
increases and decreases. The selection is a schedule of observations,
with increasing dates in both coordinates. There is no branch circuit
inside this statement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

variable {x : Tape} {n k : Nat}

theorem Holds.test (h : Holds x (n+1) k) : passes x 8 n=(k==0) := by
  have a : trace x (n+1) 8=pulse ++ [if k=0 then hot else cold] := by
    cases k with
    | zero => exact h
    | succ k =>
      rw [Holds,show length (k+1)=8+(7*k+7) by unfold length;omega,join,more] at h
      have e := congrArg (List.take 8) h
      rw [List.take_append_of_le_length (by rw [size];omega),List.take_of_length_le
        (by rw [size];omega)] at e
      exact e
  rw [show 8=7+1 by decide,join] at a
  have b := (List.append_inj a (size _ _ 7)).2
  rw [trace,List.cons.injEq] at b
  change (state (passes x 7) (n+1)).bit=_
  rw [b.1];cases k <;> rfl

theorem Holds.unique {m : Nat} (a : Ready x (n+1) k stock)
    (b : Ready x (n+1) m stock) : k=m := by
  have test (i : Nat) (l : i≤k) (r : i≤m) : (k-i==0)=(m-i==0) :=
    (Holds.test (fall a i l).profile).symm.trans (Holds.test (fall b i r).profile)
  have t := test (min k m) (by omega) (by omega)
  by_cases h : k≤m
  · rw [Nat.min_eq_left h,Nat.sub_self,beq_self_eq_true] at t
    have e := beq_iff_eq.mp t.symm;omega
  rw [Nat.min_eq_right (by omega),Nat.sub_self,beq_self_eq_true] at t
  have e := beq_iff_eq.mp t;omega

def cut (a : Nat) := 27+36*a
def depth (a b : Nat) := 2*a+7*b
def width (a b : Nat) := cut a+b
def delay (a b : Nat) := date (width a b) (depth a b+8)
def time (a b : Nat) := 1+delay a b
def site (a b : Nat) : Int := ↑(time a b)-↑(cut a-1 : Nat)

theorem countAt (y v : Bool) (a b : Nat) (h : b≤count v+a) :
    Ready (passes (changed y v) (depth a b)) (cut a) (count v+a-b) stock := by
  rw [depth,passes_add]
  exact fall (rise (boot y v) a) b h

theorem upLater (a b : Nat) (h : b≤a+1) : time a b<time (a+1) b := by
  apply Nat.add_lt_add_left
  rw [delay,delay,show depth (a+1) b+8=depth a b+8+2 by unfold depth;omega]
  exact (Rec.elapsed stock _ _ _ _ 0 (by unfold depth width cut;omega)
    (by unfold width cut;omega) (by unfold width cut;omega)).1

theorem downLater (a b : Nat) (h : b≤a) : time a b<time a (b+1) := by
  apply Nat.add_lt_add_left
  rw [delay,delay,show depth a (b+1)+8=depth a b+8+7 by unfold depth;omega]
  exact (Rec.elapsed stock _ _ _ _ 0 (by unfold depth width cut;omega)
    (by unfold width;omega) (by unfold width cut;omega)).1

theorem forced (y v : Bool) (a b : Nat) (h : b≤count v+a) :
    run (trial y v) (delay a b) (site a b)=(count v+a-b==0) := by
  have r := (countAt y v a b h).profile
  have p : count v≤1 := by cases v <;> decide
  rw [show cut a=cut a-1+1 by unfold cut;omega] at r
  have t := r.test
  rw [←passes_add] at t
  exact (observeAt _ _ _ _ _ (by unfold width cut depth;omega)
    (by unfold width cut;omega)).trans t

theorem zeroTest (y : Bool) (a b : Nat) (h : b≤count y+a) :
    run (source y) (time a b) (site a b)=(count y+a-b==0) := by
  rw [time,run_add,←unedited,forced _ _ _ _ h]

theorem restored (y v : Bool) (a : Nat) :
    run (trial y v) (delay a a) (site a a)=v := by
  rw [forced _ _ _ _ (by omega),Nat.add_sub_cancel]
  cases v <;> rfl

theorem replay (y : Bool) (a : Nat) : run (source y) (time a a) (site a a)=y := by
  rw [time,run_add,←unedited,restored]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
