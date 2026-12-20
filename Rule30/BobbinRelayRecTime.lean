import Rule30.BobbinRelayRecRun

/-!
Unedited execution on one Rule 30 orbit at a strictly increasing,
input-independent sequence of dates. A change to a generated result
on one date directly changes the argument on the next date.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan
set_option Elab.async false

def width (f : Program) (j : Nat) := position f (j+2)
def time (f : Program) (j : Nat) := date (width f j) (j+1)
def location (f : Program) (j : Nat) : Int := ↑(time f j)-↑(site f j)
def signal (a b : Bool) (f : Program) := row (input a b f)

theorem room (f : Program) (j : Nat) :
    j+2≤width f j ∧ site f j<width f j ∧ site f (j+1)<width f j := by
  have a := inRange f j
  have b := inRange f (j+1)
  have c := inRange f (j+2)
  rw [show j+1+1=j+2 by omega] at b
  unfold width
  omega

theorem order (f : Program) (j : Nat) : time f j<time f (j+1) :=
  (wait dark (width f j) (width f (j+1)) (j+1) _ (by have := room f j;omega)
    (increase f (j+2)) (room f j).2.1).1

theorem sampled (a b : Bool) (f : Program) (j d : Nat) (room : site f j<d) :
    atTime (input a b f) (date d (j+1)) (site f j)=runBit a b f (j+1) :=
  (observe _ _ _ _ (by have := inRange f j;omega) room).trans (write a b f j)

theorem raw (a b : Bool) (f : Program) (j : Nat) :
    run (signal a b f) (time f j) (location f j)=runBit a b f (j+1) := by
  simpa only [signal,location,time,atTime,Cascade.frame,Int.zero_add] using
    sampled a b f j _ (room f j).2.1

/-- The output written at the previous physical contact is the
argument of the next block. -/
theorem loop (a b : Bool) (f : Program) (j : Nat) :
    run (signal a b f) (time f (j+1)) (location f (j+1)) =
      compute (f (j+1)) (run (signal a b f) (time f j) (location f j)) := by
  rw [raw,raw,runBit,update,Nat.zero_add]

theorem equalPasses {x y : Tape} {d : Nat} (h : ∀ i<d,x i=y i)
    (m i : Nat) (hi : i<d) : passes x m i=passes y m i := by
  induction m generalizing i with
  | zero => exact h _ hi
  | succ m ih => exact same_prefix ih i hi

theorem elapsed (y : Tape) (d e n m i : Nat)
    (hn : n+m≤d) (de : d<e) (inside : i<d) :
    date d n<date e (n+m) ∧
      atTime y (date e (n+m)-date d n) i=passes y m i := by
  have a : d<2^d := Nat.lt_two_pow_self
  have b : 2^d*2≤2^e := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) de
  have c : e<2^e := Nat.lt_two_pow_self
  refine ⟨by unfold date;omega,?_⟩
  let t := date e (n+m)-date d n
  have h : steps (passes y m) (m+t+2^d) i=passes y m i := by
    rw [show m+t+2^d=0+2^e by unfold t date;omega,cyclic _ _ e _ (by omega)]
    rfl
  rw [cyclic _ _ d _ inside,steps_add,cancel] at h
  rw [run_eq]
  exact h

def edited (x : Tape) (j t : Nat) (v : Bool) : Tape :=
  replace (atTime x t) j v

theorem reaches (a b : Bool) (f : Program) (j k : Nat) (v : Bool)
    (d e : Nat) (room : site f (j+1+k)<d) (de : d<e) :
    atTime (edited (input a b f) (site f j) (date d (j+1)) v)
      (date e (j+1+(k+1))-date d (j+1)) (site f (j+1+k)) =
        update f (j+1) v (k+1) := by
  have span := inRange f (j+1+k)
  have enough : j+1+(k+1)≤d := by omega
  have eq (i : Nat) (hi : i<d) :
      edited (input a b f) (site f j) (date d (j+1)) v i=
      replace (passes (input a b f) (j+1)) (site f j) v i := by
    rw [edited,replace,replace,observe _ _ _ _ (by omega) hi]
  rw [(elapsed _ d e (j+1) (k+1) _ enough de room).2,
      equalPasses eq _ _ room,redirect]

theorem intervenes (a b : Bool) (f : Program) (j : Nat) (v : Bool) :
    atTime (edited (input a b f) (site f j) (time f j) v)
      (time f (j+1)-time f j) (site f (j+1))=compute (f (j+1)) v :=
  reaches a b f j 0 v _ _ (room f j).2.2 (increase f (j+2))

end Rule30.ForwardLoom.Bobbin.Relay.Rec
