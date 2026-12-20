import Rule30.BobbinRelayRailTwinStageRenewPhysical

/-!
The keep and set commands differ in only their first ray. Leaving
that ray as a second live operand gives a two-input OR on an arbitrary
current row. Following it with a flip gives NOR. The suffix in each
case is arbitrary and independent of the two operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def gate (k : Nat) (s : Tape) :=
  Rec.concat (Nat.testBit 0x36f6f) 18
    (Repeat.unscan (pulse.take 4) (Turn.supply k (Repeat.unscan (train pulse [] (159*k)) s)))

def opcode (b : Bool) : Op := if b then .set else .keep

variable {x s : Tape} {k n : Nat}

theorem select (h : drop x (n+2)=gate k s) :
    drop x (n+1)=load (opcode (x (n+1))) k s := by
  have q (b : Bool) (i : Fin 18) :
      (0x36f6f : Nat).testBit i.val=(opcode b).word.testBit (i.val+1) := by
    decide +revert +kernel
  funext i
  cases i with
  | zero =>
    rw [drop,Nat.add_zero]
    cases x (n+1) <;> rfl
  | succ i =>
    change drop x (n+1) (i+1)=_
    rw [drop,show n+1+(i+1)=n+2+i by omega]
    change drop x (n+2) i=_
    rw [h,gate,load,adapter,Rec.concat,Rec.concat]
    by_cases a : i<18
    · rw [if_pos a,if_pos (by omega)]
      exact q _ ⟨i,a⟩
    rw [if_neg a,if_neg (by omega),show i+1-19=i-18 by omega]

theorem either (hk : 0<k) (hn : 2≤n) (h : drop x (n+2)=gate k s) :
    steps x (ticks k) (n+span k)=(x n || x (n+1)) ∧
    drop (steps x (ticks k)) (n+span k+1)=s := by
  have a := execute hk hn (select h)
  have e (p q : Bool) : (opcode q).eval p=(p || q) := by cases p <;> cases q <;> rfl
  rw [e] at a
  exact a

theorem nor (hk : 0<k) (hn : 2≤n) (h : drop x (n+2)=gate k (load .flip k s)) :
    steps x (2*ticks k) (n+2*span k)=(!(x n || x (n+1))) ∧
    drop (steps x (2*ticks k)) (n+2*span k+1)=s := by
  obtain ⟨a,e⟩ := either hk hn h
  have b := execute hk (by omega) e
  rw [a] at b
  rw [Nat.two_mul,Nat.two_mul,steps_add,←Nat.add_assoc]
  exact b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
