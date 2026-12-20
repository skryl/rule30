import Rule30.TrackSpoolSpindle
import Rule30.Cascade

/-!
A fixed western half-line that restores the stock every fourteen
ticks. In the moving frame the next stock is twenty-four sites
farther west. The data and padding bits handled in a cycle
need no additional input. A 28-bit recurrence constructs the common
western half, which is ultimately periodic.
-/
namespace Rule30.TrackSpool.Spindle
open HiddenTile (Strip tick_bit)
open Ruler (frame)
set_option maxHeartbeats 3500000

def extend (u : Nat) (b : Bool) := 2*u+b.toNat
def nextBit (v : Nat) :=
  v.testBit 23 ^^ (Quotient.Delay.Select.advance (2*v) 14).testBit 0
def stride (u : Nat) := extend u (nextBit u)%2^28
def state : Nat → Nat
  | 0 => stock
  | n+1 => stride (state n)

def tile (n : Nat) := if n<24 then stock.testBit (23-n) else nextBit (state (n-24))
def Ready (x : Row) (j : Int) := ∀n : Nat,x (j-1-↑n)=tile n
def prepare (x : Row) (j : Int) : Row := fun i =>
  if i<j then tile (j-1-i).toNat else x i

theorem bound (n : Nat) : state n<2^28 := by
  cases n
  · decide
  exact Nat.mod_lt _ (by decide)

theorem periodic : ∃m p : Nat,0<p ∧ m+p≤2^28+24 ∧ ∀i,tile (m+i+p)=tile (m+i) := by
  obtain ⟨a,b,h,l,e⟩ := Cascade.duplicate (2^28) state bound
  have z (k : Nat) : state (a+k)=state (b+k) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,state,state,ih]
  refine ⟨24+a,b-a,by omega,by omega,?_⟩
  intro i
  rw [tile,tile,if_neg (by omega),if_neg (by omega),
    show 24+a+i+(b-a)-24=b+i by omega,show 24+a+i-24=a+i by omega,z]

theorem loaded (x : Row) (j : Int) : Ready (prepare x j) j := by
  intro n
  rw [prepare,if_pos (by omega),show (j-1-(j-1-↑n)).toNat=n by omega]

theorem high (z : Nat) (b : Bool) (i : Nat) :
    (extend z b).testBit (i+1)=z.testBit i := by
  rw [extend,show 2=2^1 by rfl,Nat.testBit_two_pow_mul_add _ (by cases b <;> decide),
    if_neg (by omega),Nat.add_sub_cancel]

theorem low (z : Nat) (b : Bool) : (extend z b).testBit 0=b := by
  rw [extend,show 2=2^1 by rfl,Nat.testBit_two_pow_mul_add _ (by cases b <;> decide),
    if_pos (by decide)]
  cases b <;> decide

theorem flip (z : Nat) (b : Bool) (t : Nat) :
    (Quotient.Delay.Select.advance (extend z b) t).testBit 0=
      ((Quotient.Delay.Select.advance (2*z) t).testBit 0 ^^ b) ∧
    ∀i : Nat,0<i → (Quotient.Delay.Select.advance (extend z b) t).testBit i=
      (Quotient.Delay.Select.advance (2*z) t).testBit i := by
  induction t with
  | zero =>
    have c : 2*z=extend z false := by rw [extend,Bool.toNat_false,Nat.add_zero]
    simp only [Quotient.Delay.Select.advance,c,low,Bool.false_xor,true_and]
    intro i l
    rw [show i=i-1+1 by omega,high,high]
  | succ t ih =>
    simp only [Quotient.Delay.Select.advance,tick_bit]
    constructor
    · rw [ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      exact (by decide : ∀u v w b : Bool,
        localRule (u ^^ b) v w=(localRule u v w ^^ b)) _ _ _ _
    intro i l
    rw [ih.2 _ l,ih.2 _ (by omega),ih.2 _ (by omega)]

theorem reset (z : Nat) :
    (Quotient.Delay.Select.advance (extend z (nextBit z)) 14).testBit 0=z.testBit 23 := by
  rw [(flip _ _ _).1,nextBit]
  exact (by decide : ∀a b : Bool,(a ^^ (b ^^ a))=b) _ _

variable {x : Row} {j : Int} {b : Bool}

theorem Ready.first (s : Ready x j) : Strip x (j-24) 24 stock := by
  intro i l
  rw [show j-24+↑i=j-1-↑(23-i:Nat) by omega,s,tile,if_pos (by omega),
    show 23-(23-i)=i by omega]

theorem Ready.window (s : Ready x j) (h : X x j b) (n : Nat) :
    Strip x (j-24-↑n) 28 (state n) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,state]
    intro i l
    by_cases p : i<24
    · exact s.first i p
    rw [show j-24+↑i=j+↑(i-24:Nat) by omega,h _ (by omega)]
    exact (by decide : ∀a : Bool,∀q : Fin 28,24≤q.val →
      (letter a).testBit (q.val-24)=stock.testBit q.val) b ⟨i,l⟩ (by dsimp;omega)
  | succ n ih =>
    intro i l
    rw [state,stride,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    cases i with
    | zero =>
      rw [low,show j-24-↑(n+1:Nat)+↑(0:Nat)=j-1-↑(24+n:Nat) by omega,s,tile,
        if_neg (by omega),Nat.add_sub_cancel_left]
    | succ i =>
      rw [high,show j-24-↑(n+1:Nat)+↑(i+1:Nat)=j-24-↑n+↑i by omega,ih _ (by omega)]

theorem Ready.wide (s : Ready x j) (h : X x j b) (n : Nat) :
    Strip x (j-25-↑n) 29 (extend (state n) (nextBit (state n))) := by
  intro i l
  cases i with
  | zero =>
    rw [low,show j-25-↑n+↑(0:Nat)=j-1-↑(24+n:Nat) by omega,s,tile,
      if_neg (by omega),Nat.add_sub_cancel_left]
  | succ i =>
    rw [high,show j-25-↑n+↑(i+1:Nat)=j-24-↑n+↑i by omega]
    exact s.window h n i (by omega)

theorem Ready.again (s : Ready x j) (h : X x j b) :
    Ready (frame x 14) (j-24) := by
  intro n
  have g := (Quotient.Delay.Select.steps (s.wide h n) 14) 0 (by decide)
  have k := s.window h n 23 (by decide)
  rw [reset,show j-25-↑n+↑(0:Nat)=j-24-1-↑n by omega] at g
  rw [show j-24-↑n+↑(23:Nat)=j-1-↑n by omega,s] at k
  exact g.trans k.symm

end Rule30.TrackSpool.Spindle
