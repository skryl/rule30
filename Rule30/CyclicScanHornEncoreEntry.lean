import Rule30.CyclicScanHornEncorePin

/-! A third assignment at any later surviving emission. It works equally well after both earlier diagnostic writes and on the ordinary unedited orbit. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
set_option Elab.async false

def witness (x : Row) (p q r : Nat) (u v : Bool) :=
  path x p q u v (time p q r)
def rewriteBit (x : Row) (p q r : Nat) (u v w : Bool) :=
  put (witness x p q r u v) (!w)
def experiment (x : Row) (p q r : Nat) (u v w : Bool) (t : Nat) :=
  if t<time p q r then path x p q u v t
  else run (rewriteBit x p q r u v w) (t-time p q r)

theorem select (p q r : Nat) (v : Bool) :
    label p q v true (turnAt p q r)=final v false := by
  have d := dates p q
  rw [label,turnAt,if_neg (by omega),if_neg (by omega),if_neg (by omega),tail,
    show boundary p q true=late p q by rfl,if_neg (by omega),Nat.add_sub_cancel_left,
    odd,decide_eq_false (by omega)]

theorem reach (p q r : Nat) :
    quarter (second p q)≤tick (turnAt p q r) ∧ tick (turnAt p q r)<time p q r ∧
    time p q r+4096<tick (turnAt p q r+1) := by
  have h := clock p q
  unfold time turnAt tick period at *
  omega

variable {x : Row} {p q : Nat} {a : Bool}

theorem forward (x : Row) (p q r : Nat) (u v : Bool) (t : Nat) :
    path x p q u v (tick (turnAt p q r)+t)=run (path x p q u v (tick (turnAt p q r))) t := by
  have h := reach p q r
  have d := clock p q
  rw [path,path,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    ←run_add,show tick (turnAt p q r)+t-quarter (second p q)=
      tick (turnAt p q r)-quarter (second p q)+t by omega]

theorem armed (g : Ready x p q a true) (r : Nat) (u v : Bool) :
    Pin (witness x p q r u v) p q r v := by
  have d := interval p q
  have h := branch g u v (turnAt p q r)
  rw [choice,if_neg (by unfold turnAt;omega),if_neg (by unfold turnAt;omega),select] at h
  rw [witness,time,forward]
  exact contact h

theorem stock (g : Ready x p q a true) (r : Nat) :
    Pin (run x (time p q r)) p q r a := by
  have d := armed g r a a
  rwa [witness,ordinaryPath g] at d

theorem replaced (g : Ready x p q a true) (r : Nat) (u v w : Bool) :
    Pin (rewriteBit x p q r u v w) p q r w :=
  (armed g r u v).update w

theorem unedited (g : Ready x p q a true) (r t : Nat) :
    experiment x p q r a a a t=run x t := by
  have b : rewriteBit x p q r a a a=witness x p q r a a := (armed g r a a).same
  rw [experiment]
  split
  · exact ordinaryPath g _
  rw [b,witness,ordinaryPath g,←run_add,Nat.add_sub_of_le (by omega)]

end Rule30.CyclicScan.Horn.Encore
