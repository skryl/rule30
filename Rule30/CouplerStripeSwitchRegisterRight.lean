import Rule30.CouplerStripeSwitchArrivalAcross

/-! On the right-moving ray k, Rule 30 flips the current
bit by a mask from its two eastern neighbors. Every return of
an eastern tail extends one site farther west in twice the time. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

def right (x : Row) (t : Nat) : Row := fun j => Rule30.run x t (j+↑t)

@[simp] theorem start (x : Row) : right x 0=x := by
  funext j
  simp [right,Rule30.run]

theorem advance (x : Row) (t : Nat) (j : Int) :
    right x (t+1) j=(right x t j ^^ (right x t (j+1) || right x t (j+2))) := by
  simp only [right,Rule30.run,Rule30.step,Rule30.localRule]
  rw [show j+↑(t+1:Nat)-1=j+↑t by omega,
    show j+↑(t+1:Nat)+1=j+2+↑t by omega,
    show j+↑(t+1:Nat)=j+1+↑t by omega]

theorem add (x : Row) (s t : Nat) : right x (s+t)=right (right x s) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    funext j
    rw [←Nat.add_assoc,advance,ih,advance]

theorem west (x : Row) (t : Nat) (j : Int) :
    right x t j=ray x t (j+2*↑t) := by
  rw [right,ray,show j+2*↑t-↑t=j+↑t by omega]

def Shared (i : Int) (x y : Row) := ∀j,i≤j → x j=y j

def Cycle (x : Row) (i : Int) (p : Nat) := Shared i (right x p) x

variable {i : Int} {x y : Row} {p : Nat}

theorem Shared.after (h : Shared i x y) (t : Nat) : Shared i (right x t) (right y t) := by
  induction t with
  | zero => simp [h]
  | succ t ih =>
    intro j l
    rw [advance,advance,ih _ l,ih _ (by omega),ih _ (by omega)]

theorem Cycle.later (h : Cycle x i p) (t : Nat) :
    Shared i (right x (p+t)) (right x t) := by
  rw [add]
  exact Shared.after h t

theorem Cycle.times (h : Cycle x i p) (k : Nat) : Cycle x i (p*k) := by
  induction k with
  | zero => intro j _;simp
  | succ k ih =>
    intro j l
    rw [Nat.mul_succ,Nat.add_comm,h.later _ _ l,ih j l]

theorem flip (h : Shared (i+1) x y) (t : Nat) :
    (right x t i ^^ right y t i)=(x i ^^ y i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [advance,advance,h.after t (i+1) (by omega),h.after t (i+2) (by omega)]
    rw [show ∀a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide,ih]

theorem Cycle.double (h : Cycle x (i+1) p) : Cycle x i (p*2) := by
  intro j l
  by_cases q : i+1≤j
  · exact h.times 2 _ q
  rw [show j=i by omega,Nat.mul_two,add]
  have v := flip h p
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ v

theorem Cycle.extend (h : Cycle x i p) (n : Nat) :
    Cycle x (i-↑n) (p*2^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    apply Cycle.double
    rwa [show i-↑(n+1:Nat)+1=i-↑n by omega]

theorem periodic (h : Shared i x background) : Cycle x i 490 := by
  intro j l
  rw [h.after 490 _ l,h _ l,right,Arrival.motion]
  exact sameBase _ _ (by omega)

end Rule30.WriteChain.Switch.Register
