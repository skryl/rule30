import Rule30.CouplerStripeSelectRearmFirst

/-! The footer adds between one and nine ordinary 64-tick
units. This makes the exterior phase independent of the list.
Every program starts with an address at physical site zero. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Switch.Register (right)

def footer (rs : List Record) := 8-rs.length%9

def program (rs : List Record) := Code.short rs ++ [(footer rs,last)]

def time (rs : List Record) := Code.elapsed (program rs)

def origin (rs : List Record) := Code.size (program rs)

def seed (f : Bool) (rs : List Record) (b : Bool) : Row :=
  fun j => field f (program rs) b (origin rs+j)

theorem span (rs : List Record) :
    time rs=64*(rs.length+9-rs.length%9) ∧ time rs%576=0 := by
  unfold time program
  rw [Code.append,Code.length,Code.elapsed,Code.elapsed,delay,footer]
  dsimp only
  omega

theorem twice (rs : List Record) : origin rs=2*↑(time rs) := rfl

theorem neutral (rs : List Record) (b : Bool) : follow (rs++[last]) b=follow rs b := by
  induction rs generalizing b with
  | nil => simp [follow,identical]
  | cons r rs ih => rw [List.cons_append,follow,follow,ih]

theorem passed (rs : List Record) (b : Bool) :
    Code.value (program rs) b=follow rs b := by
  simp [Code.value,program,Code.short,Function.comp_def,neutral]

theorem leftSide (f : Bool) (rs : List Record) :
    Agree (-129-13*↑(time rs)) (passive f (program rs)) (ground f) := by
  apply recover
  intro j l
  have h := (span rs).2
  rw [motion,time,toGoal,target,if_pos (by omega), exterior f _ l]
  apply same
  unfold time at h
  omega

theorem outside (f : Bool) (rs : List Record) (b : Bool) (j : Int) :
    (j≤ -129-15*↑(time rs) → seed f rs b j=ground f j) ∧
    (1<j → seed f rs b j=false) := by
  constructor
  · intro l
    have h := (span rs).2
    rw [seed,twice,field,if_pos (by omega),leftSide f rs _ (by omega)]
    exact same _ _ _ (by omega)
  intro l
  have u := Code.bound (program rs)
  rw [seed,origin,field,if_neg (by omega)]
  exact Code.finite _ _ _ (.inr (by omega))

theorem independent (f : Bool) (rs : List Record) (b : Bool) (j : Int) (u : j≠0) :
    seed f rs b j=seed f rs (!b) j := by
  rw [seed,seed,origin,field,field,Code.seed,Code.seed,if_neg (by omega :
    Code.size (program rs)+j≠Code.size (program rs)),if_neg (by omega :
    Code.size (program rs)+j≠Code.size (program rs))]

theorem command (f : Bool) (rs : List Record) (b : Bool) : Command (seed f rs b) 0 b := by
  unfold Command seed
  simp only [Int.add_zero, Int.zero_add]
  exact (ready f _ _).command

theorem move (f : Bool) (rs : List Record) (b : Bool) (t : Nat) (j : Int) :
    ray (seed f rs b) t j=ray (field f (program rs) b) t (origin rs+j) := by
  induction t generalizing j with
  | zero => rw [zero,zero];rfl
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih,ih,ih,
      show origin rs+(j-2)=origin rs+j-2 by omega,
      show origin rs+(j-1)=origin rs+j-1 by omega]

theorem aim (f : Bool) (rs : List Record) (b : Bool) (t : Nat) (j : Int) :
    ray (seed f rs b) t j=right (field f (program rs) b) t (origin rs-2*↑t+j) := by
  rw [move,transfer]
  congr 1
  omega

end Rule30.WriteChain.Select.Rearm
