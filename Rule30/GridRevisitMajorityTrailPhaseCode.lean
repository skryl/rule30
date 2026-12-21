import Rule30.GridRevisitMajorityTrailPhase

/-!
Append one raw bit to a phase word. Every previously occupied ray stays unchanged. The intervening rays can depend on the preceding word.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {x y : Tape} {u v : List Bool} {r k i : Nat}

def span : Nat → Nat
  | 0 => 1
  | k+1 => pin k+1

theorem width (k : Nat) : span k≤2^k+1 := by
  cases k with
  | zero => decide
  | succ k => rw [span,Nat.pow_succ,Nat.mul_comm]; exact Nat.add_le_add_right (bound _) _

theorem origin : pin 0=1 := by decide +kernel

theorem growth (k : Nat) : span k≤pin k := by
  cases k with
  | zero => rw [span,origin]; exact Nat.le_refl _
  | succ k => exact inc k

def extend (k r : Nat) (b : Bool) :=
  if steps spike r (pin k)=b then r else r+2^k

def time : List Bool → Nat
  | [] => 0
  | b::v => extend v.length (time v) b

def tape (v : List Bool) := steps spike (time v)
def load (v : List Bool) (s : Tape) := Rec.concat (tape v) (span v.length) s

theorem step (b : Bool) (v : List Bool) :
    time (b::v)=time v ∨ time (b::v)=time v+2^v.length := by
  rw [time,extend]
  split <;> simp

theorem small (v : List Bool) : time v<2^v.length := by
  induction v with
  | nil => decide
  | cons b v ih =>
    rw [List.length_cons,Nat.pow_succ]
    rcases step b v with l | l <;> omega

theorem old (b : Bool) (v : List Bool) : ∀i<pin v.length,tape (b::v) i=tape v i := by
  unfold tape
  rcases step b v with l | l
  · rw [l];intros;rfl
  · rw [l];exact cycle _ _

theorem current (b : Bool) (v : List Bool) : tape (b::v) (pin v.length)=b := by
  rw [tape,time,extend]
  split
  · assumption
  next h =>
    rw [flip]
    exact (by decide : ∀a b : Bool,a≠b → (!a)=b) _ _ h

theorem fixed (b : Bool) (v : List Bool) (x y : Tape) :
    ∀i<span v.length,load (b::v) x i=load v y i := by
  intro i h
  have u : i<pin v.length := Nat.lt_of_lt_of_le h (growth _)
  rw [load,load,Rec.concat,Rec.concat,List.length_cons,span,if_pos (by omega),if_pos h,old b v i u]

theorem put (b : Bool) (v : List Bool) (s : Tape) :
    load (b::v) s (pin v.length)=b := by
  rw [load,List.length_cons,span,Rec.concat,if_pos (by omega),current]

theorem paired (b : Bool) (v : List Bool) (s : Tape) :
    load (b::v) s=RingScan.replace (load ((!b)::v) s) (pin v.length) b := by
  funext i
  by_cases e : i=pin v.length
  · rw [e,put,RingScan.replace,if_pos rfl]
  rw [RingScan.replace,if_neg e,load,load,List.length_cons,List.length_cons,span,Rec.concat,Rec.concat]
  split
  · rw [old b v i (by omega),old (!b) v i (by omega)]
  rfl

theorem unique_time (a : u.length=v.length) (h : time u=time v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at a
    | cons c v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at a
      have eq : time u=time v := by
        have x := step b u
        have y := step c v
        have q := small u
        have p := small v
        rw [a] at x q
        omega
      have f := ih a eq
      subst u
      have t := current b v
      rw [tape,h] at t
      have e := current c v
      rw [tape] at e
      exact congrArg (fun d=>d::v) (t.symm.trans e)

end Trail.Phase

end Rule30.Grid.Revisit.Majority
