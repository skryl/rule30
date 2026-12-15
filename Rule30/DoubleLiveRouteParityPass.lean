import Rule30.DoubleLiveRouteParityMachine

/-!
Exact source instruction counts at all pass boundaries. This also
identifies the controller at the odd branch as that of the unique
forward orbit of the ordinary machine.
-/
namespace Rule30.Two.Scale.Switch
open Halve (side swap_side)

variable {mode : Bool} {k d x y n : Nat}

theorem pair (mode : Bool) (k d x y : Nat) :
    iterateSource (step (program mode)) (check mode k d (x+2) y false)
      (rate 1 (fast mode k d)+2)=check mode k d x (y+1) false := by
  rw [check,check,bit_next]
  cases fast mode k d <;> cases e : side k <;>
    simp [test,orient,e,rate,base,iterateSource,step,program,Scale.program,hit,pay,
      table,Nat.mul_succ] <;> rfl

theorem pairs (mode : Bool) (k d x y count : Nat) :
    iterateSource (step (program mode)) (check mode k d (x+2*count) y false)
      ((rate 1 (fast mode k d)+2)*count)=check mode k d x (y+count) false := by
  induction count generalizing y with
  | zero => simp [iterateSource]
  | succ count ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.mul_succ,Nat.add_comm _ (rate 1 _+2),
      then_more,pair,ih,show y+1+count=y+(count+1) by omega]

def mass (mode : Bool) (k d : Nat) := base 1^(stage mode k)*d

def cost (mode : Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => cost mode k (2*d) + ((rate 1 mode+2)*mass mode k d + 1)

theorem transfer (mode : Bool) (k d : Nat) (l : 0<d) :
    iterateSource (step (program mode)) (check mode k (2*d) (mass mode k (2*d)) 0 false)
      ((rate 1 mode+2)*mass mode k d + 1)=
      check mode (k+1) d (mass mode (k+1) d) 0 false := by
  let y := mass mode k d
  have g : y≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (base_pos 1)) l)
  obtain ⟨f,q⟩ := update k d y mode rfl
  have p := pairs mode k (2*d) 0 0 y
  rw [Nat.zero_add,Nat.zero_add,f] at p
  rw [show mass mode k (2*d)=2*y by unfold y mass;ac_rfl,then_more,p,iterateSource,
    iterateSource,check,check,test,test,f,q]
  have e : mass mode (k+1) d=rate 1 mode*y := by
    cases mode <;> simp [mass,rate,stage,y,Nat.pow_succ]
    ac_rfl
  rw [e,swap_side]
  cases side k <;> simp [orient,step,program,miss,g,bit,odd,fast]

theorem reached (mode : Bool) (k d : Nat) (l : 0<d) (e : n=2^k*d) :
    iterateSource (step (program mode)) (check mode 0 n n 0 false) (cost mode k d)=
      check mode k d (mass mode k d) 0 false := by
  induction k generalizing d with
  | zero =>
    simp at e
    subst n
    cases mode <;> simp [cost,mass,stage,iterateSource]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at e
    rw [cost,then_more,ih (2*d) (by omega) e,transfer _ _ _ l]

def oddCost (mode : Bool) (k d y : Nat) :=
  cost mode k d + ((rate 1 (fast mode k d)+2)*y + 1)

theorem arrived (e : n=2^k*d) (h : 2*y+1=mass mode k d) :
    iterateSource (step (program mode)) (check mode 0 n n 0 false) (oddCost mode k d y)=
      check mode k d 0 y true := by
  have l : 0<d := by
    by_cases a : d=0
    · simp [mass,a] at h
    omega
  have p := pairs mode k d 1 0 y
  rw [Nat.add_comm 1,Nat.zero_add] at p
  rw [oddCost,then_more,reached _ _ _ l e,← h,then_more,p,iterateSource,iterateSource]
  cases e : side k <;> simp [check,test,orient,step,program,hit,e]

end Rule30.Two.Scale.Switch
