import Rule30.BobbinLogicTailPrimeEpochSwitchAmount

/-!
An instruction table of length 2^m from successive raw samples. A
transition away from the initial sign increments the high operand.
The reverse transition decrements it. No allowed decrement underflows.
The table repeats, and each complete pass increases the high operand
by one. Its individual instructions need not be monotone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Ruler.Tapped.Flow (Digital)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

inductive Op
  | hold
  | inc
  | dec
deriving DecidableEq

def select (old next : Bool) : Op :=
  if old then if next then .hold else .dec else if next then .inc else .hold

def Op.act : Op → Nat → Nat
  | .hold,y => y
  | .inc,y => y+1
  | .dec,y => y-1

def Op.changes (o : Op) := decide (o≠.hold)

def instruction (f : Signals) (m x : Nat) := select (bias f m x) (bias f m (x+1))

def step (f : Signals) (m : Nat) (v : State) : State :=
  (phase m (v.1+1),(instruction f m v.1).act v.2)

def run (f : Signals) (m : Nat) (v : State) : Nat → State
  | 0 => v
  | t+1 => step f m (run f m v t)

variable {m n x y : Nat} {f : Signals}

private theorem select_act (q : Nat) (a b : Bool) :
    (select a b).act (q+a.toNat)=q+b.toNat := by
  cases a <;> cases b <;> simp [select,Op.act]

private theorem next_amount (p : Digital f) (hx : x<2^m) :
    amount f m (x+1)=(bias f m (x+1)).toNat := by
  by_cases l : x+1<2^m
  · rw [amount,phase,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,Nat.zero_add]
  have u : f (2^m) m=(!f 0 m) := by simpa only [Nat.zero_add] using p m 0
  rw [show x+1=2^m by omega,amount,phase,Nat.div_self (Nat.two_pow_pos _),
    Nat.mod_self,bias,bias,u]
  cases f 0 m <;> rfl

theorem step_view (p : Digital f) (m n : Nat) :
    step f m (view f m n)=view f m (n+1) := by
  have e : n+1=phase m n+1+2^m*(n/2^m) := by
    unfold phase
    have := Nat.mod_add_div n (2^m)
    omega
  rw [e,cycle,next_amount p (below m n)]
  change (phase m (phase m n+1),(instruction f m (phase m n)).act
    (n/2^m+(bias f m (phase m n)).toNat))=_
  rw [instruction,select_act,Nat.add_comm (n/2^m)]

theorem safe (f : Signals) (m n : Nat) :
    instruction f m (phase m n)=.dec → 0<amount f m n := by
  unfold instruction amount
  cases bias f m (phase m n) <;> cases bias f m (phase m n+1) <;>
    simp [select]

theorem execute (p : Digital f) (hx : x<2^m) (hy : 0<y) (t : Nat) :
    run f m (x,y) t=view f m (setting f m x y+t) := by
  induction t with
  | zero => exact (independent f hx hy).2.symm
  | succ t ih => rw [run,ih,step_view p,Nat.add_assoc]

theorem gain (p : Digital f) (hx : x<2^m) (hy : 0<y) (t j : Nat) :
    let v := run f m (x,y) t
    run f m (x,y) (t+2^m*j)=(v.1,v.2+j) := by
  dsimp only
  rw [execute p hx hy,execute p hx hy,←Nat.add_assoc,cycle]
  rfl

theorem changes (p : Digital f) (m n : Nat) :
    (instruction f m (phase m n)).changes=(f n m ^^ f (n+1) m) := by
  have e := Lag.lookup.low logical f m _ _ (lower m n)
  rw [Lag.lookup.toggles logical_digits p,Lag.lookup.toggles logical_digits p,
    Capture.Relation.delta,Capture.Relation.delta] at e
  rw [←e,instruction,bias,bias]
  exact (show ∀a b c : Bool,
    (select (a ^^ c) (b ^^ c)).changes=(a ^^ b) by decide) _ _ _

/-- Select any two input bits of the finite operand. Hold versus
    arithmetic change is a signed Boolean AND on one shared context. -/
theorem control_at {g : Signals} (q : Digital g) (p : Digital f) {a b : Nat} (lt : a<b) (hi : b<m) :
    ∃aux l r z,∀u v,∃x<2^m,
      Arithmetic.Agree m (g x) (Lag.branch aux a b u v) ∧
      (instruction f m x).changes=(z ^^ ((u ^^ l) && (v ^^ r))) := by
  obtain ⟨aux,l,r,z,gate⟩ := Lag.gate (Lag.lookup.odd q p m) lt hi
  refine ⟨aux,l,r,z,fun u v => ?_⟩
  obtain ⟨x,hx,w⟩ := Lag.assign q m (Lag.branch aux a b u v)
  have eq := w 0
  rw [Nat.mul_zero,Nat.add_zero] at eq
  have e := changes p m x
  rw [phase,Nat.mod_eq_of_lt hx] at e
  refine ⟨x,hx,eq,?_⟩
  rw [e,←gate,Lag.lookup.low g f m _ _ (show Arithmetic.Agree m
    (Lag.branch aux a b u v) (g x) from fun j h => (eq j h).symm),
    Lag.lookup.toggles q p]
  rfl

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
