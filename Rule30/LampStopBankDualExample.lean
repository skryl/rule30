import Rule30.LampStopBankDualSingle
import Rule30.TrackSpoolDuoTwinPairReverse

/-!
Two decrements of X. Use a single unary bitmap with arbitrary
inert prefix and suffix lengths. Erasing the *first survivor* is
a one-site diagnostic at a known address, independent of X for
a fixed layout. The first branch is unchanged for every X>0.
The second branch and the stationary verdict both reverse.
-/
namespace Rule30.LampStop.Bank.Dual.Example
open TrackSpool
open TrackSpool.Duo.Twins
open Pair.Example (program start)
open DoubleRelay.Bobbin Track
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2500000

def data (x z m : Nat) : Twin.Bank :=
  List.replicate z none ++ List.replicate (2^x) (some true) ++
    List.replicate (m-(z+2^x)) none
def row (x z m : Nat) := board program 0 (data x z m) []

theorem same : Single.OnAxis program 0 := by intro b;cases b <;> rfl

theorem inert (k : Nat) : Twin.size true (List.replicate k none)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,Twin.size_cons,ih];rfl

theorem fit (x y z m : Nat) : Single.Fit program (start x y) (data x z m) := by
  change Twin.size true (data x z m)=2^x
  rw [data,Twin.size_append,Twin.size_append,inert,inert,Twin.size_repeat]
  simp

variable {x z m : Nat} (h : z+2^x≤m)

theorem first (z : Nat) (u : Twin.Bank) :
    ((Twin.halve true false (List.replicate z none ++ some true :: u)).map (Twin.hit true))[z]?=
      some true := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ,List.cons_append,Twin.halve,List.map_cons,List.getElem?_cons_succ]
    exact ih

include h

theorem length : (data x z m).length=m := by simp [data];omega

theorem lit : raw (row x z m) (2*m+1) z=true := by
  have e : z<(data x z m).length := by rw [length h];have := Nat.two_pow_pos x;omega
  have g := displayed program 0 (installed program 0 (data x z m) []) z e
  dsimp only [count,List.length_nil,Nat.add_zero] at g
  rw [length h] at g
  change ((Twin.halve true false (data x z m)).map (Twin.hit true))[z]?=
    some (raw (row x z m) (2*m+1) z) at g
  have p : ((Twin.halve true false (data x z m)).map (Twin.hit true))[z]?=some true := by
    rw [data,List.append_assoc]
    generalize eq : 2^x=k
    cases k with
    | zero => have := Nat.two_pow_pos x;omega
    | succ k => rw [List.replicate_succ,List.cons_append];exact first _ _
  exact Option.some.inj (g.symm.trans p)

theorem physical (y t : Nat) :
    detector.fires (run (row x z m) t) ↔ t=date (2*m+1) ∧
      Halts (Two.step program) (Two.stopped program) (start x y) := by
  have a := (Single.result program (start x y) (fit x y z m) (installed program _ _ _)
    same (Pair.Example.live x y)).2.2 t
  rw [length h,Pair.Example.stops] at a
  rw [Pair.Example.halts]
  exact a

theorem erased (j : Nat) (r : j<m) (hit : raw (row x z m) (2*m+1) j=true) (l : 0<x) :
    let n := 2*m+1
    let a := row x z m
    let y := altered a n j
    (∀i,y (tick (2*j)) i≠run a (tick (2*j)) i ↔ i=site n (n-(2*j+1))) ∧
    Pair.stored a (2*m) 0=decide (x=1) ∧
    y (High.tick (2*m)) (High.site n 1)=(!decide (x=1)) ∧
    Pair.read a n=⟨false,decide (x=1)⟩ ∧
    observed y n n 0=⟨false,!decide (x=1)⟩ ∧
    (∀t,detector.fires (run a t) ↔ t=date n ∧ x=1) ∧
    (∀t,detector.fires (y t) ↔ t=date n ∧ x≠1) := by
  have e : Ready program (start x 0).pc (data x z m) [] (row x z m) :=
    installed program _ _ _
  have j0 : j<(data x z m).length := by rw [length h];exact r
  have j1 : raw (row x z m) (2*(data x z m).length+1) j=true := by rw [length h];exact hit
  have k : tested program (start x 0)=false := decide_eq_false (Nat.ne_of_gt l)
  have store := Single.store program (start x 0) (fit x 0 z m) e j j0 j1 k
  have c := Single.cause program (start x 0) (fit x 0 z m) e same
    (Pair.Example.live x 0) j j0 j1
  dsimp only at store c
  rw [length h] at store c
  have s : Pair.stored (row x z m) (2*m) 0=decide (x=1) := by
    refine store.1.trans ?_
    change (true && decide (x-1=0))=decide (x=1)
    simp;omega
  rw [s] at store
  refine ⟨c.1,s,store.2,c.2.1.trans (Pair.Example.original 0 l),
    c.2.2.1.trans (congrArg Pair.changed (Pair.Example.original 0 l)),?_,?_⟩
  · intro t;rw [c.2.2.2.1 t,Pair.Example.stops]
  intro t;rw [c.2.2.2.2 t,Pair.Example.opposite 0 l]

theorem first_erased (l : 0<x) (t : Nat) :
    detector.fires (altered (row x z m) (2*m+1) z t) ↔ t=date (2*m+1) ∧ x≠1 :=
  (erased h z (by have := Nat.two_pow_pos x;omega) (lit h) l).2.2.2.2.2.2 t

end Rule30.LampStop.Bank.Dual.Example
