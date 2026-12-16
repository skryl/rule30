import Rule30.DoubleRelayBobbinTrackRetryMark

/-! At each queue opening three cells give the ternary answer with one
redundant bit. The parity depends only on the common panel and address.
Each of these cells can also be read in any later copy of its period,
independently of the other two. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

inductive Channel where
  | head | early | late
deriving DecidableEq, Repr

def name (r : Bool) : Option Bool → Channel → Bool
  | none, .head => true
  | none, .early => r
  | none, .late => true
  | some false, .head => true
  | some false, .early => !r
  | some false, .late => false
  | some true, .head => false
  | some true, .early => false
  | some true, .late => r

theorem parity (r : Bool) (b : Option Bool) :
    (name r b .head ^^ name r b .early ^^ name r b .late)=r := by
  cases r <;> cases b with
  | none => rfl
  | some a => cases a <;> rfl

def index (j : Nat) : Channel → Nat
  | .head => j+1
  | _ => j+2

def due (j : Nat) : Channel → Nat
  | .late => 2^j*3
  | _ => 2^j

def date (j : Nat) (c : Channel) (k : Nat) :=
  due j c+2^(index j c)*(2*k)

def readAt (q : Queue.Panel) (j : Nat) (x : Row) (k : Channel → Nat) (c : Channel) :=
  q.after x (date j c (k c)) (q.tap (index j c))

variable (q : Queue.Panel) (j : Nat) (w : Word)

theorem soon :
    q.after (q.deck j w) (2^j) (q.tap (j+2))=
      name (reference q j) w.head? .early := by
  rw [Queue.Panel.deck,q.clock,Queue.formula]
  rw [show 2^j*(Queue.body w+1)+2^j=2^j*(Queue.body w+1+1) from
    (Nat.mul_succ ..).symm]
  cases w with
  | nil =>
    rw [Queue.body,show 0+1+1=2+4*0 by decide,half]
    simp [name]
  | cons b u =>
    rw [Queue.body]
    let n := Queue.body u
    cases b
    · rw [show 4+2*false.toNat+8*n+1+1=2+4*(1+2*n) by simp;omega,half,
        decide_eq_true (by omega : (1+2*n)%2=1)]
      simp [name]
    rw [show 4+2*true.toNat+8*n+1+1=4*(2+2*n) by simp;omega,zero,
      decide_eq_false (by omega : ¬(2+2*n)%2=1)]
    rfl

theorem late_read :
    q.after (q.deck j w) (2^j*3) (q.tap (j+2))=
      name (reference q j) w.head? .late := by
  rw [Queue.Panel.deck,q.clock,Queue.formula,←Nat.mul_add]
  cases w with
  | nil =>
    rw [Queue.body,show 0+1+3=4*1 by decide,zero]
    rfl
  | cons b u =>
    rw [Queue.body]
    let n := Queue.body u
    cases b
    · rw [show 4+2*false.toNat+8*n+1+3=4*(2+2*n) by simp;omega,zero,
        decide_eq_false (by omega : ¬(2+2*n)%2=1)]
      rfl
    rw [show 4+2*true.toNat+8*n+1+3=2+4*(2+2*n) by simp;omega,half,
      decide_eq_false (by omega : ¬(2+2*n)%2=1)]
    simp [name]

theorem immediate (c : Channel) :
    q.after (q.deck j w) (due j c) (q.tap (index j c))=
      name (reference q j) w.head? c := by
  cases c with
  | early => exact soon ..
  | late => exact late_read ..
  | head =>
    have g := Contact.ray q j w
    cases e : q.after (q.deck j w) (2^j) (q.tap (j+1)) <;>
      rw [e] at g <;>
      cases w with
      | nil => simp [due,index,e,name] at g ⊢
      | cons b w => cases b <;> simp [due,index,e,name] at g ⊢

theorem delayed (k : Channel → Nat) :
    readAt q j (q.deck j w) k=name (reference q j) w.head? := by
  funext c
  rw [readAt,date,Queue.Panel.deck,q.clock,←Nat.add_assoc,q.stride,
    decide_eq_false (by omega : ¬(2*k c)%2=1),Bool.xor_false,←q.clock]
  exact immediate ..

theorem postponed (c : Channel) (k : Nat) : k<date j c k := by
  have p : 0<due j c := by cases c <;> simp [due,Nat.two_pow_pos]
  have h := Nat.le_mul_of_pos_left (2*k) (Nat.two_pow_pos (index j c))
  rw [date]
  omega

def recover (lost : Channel) (r : Bool) (a : Channel → Bool) : Option Bool :=
  let h := if lost=.head then (a .early ^^ a .late ^^ r) else a .head
  if h then
    let last := if lost=.late then (a .early == r) else a .late
    if last then none else some false
  else some true

theorem disregards {a b : Channel → Bool} (c : Channel) (r : Bool)
    (g : ∀d,d≠c → a d=b d) : recover c r a=recover c r b := by
  cases c <;> simp [recover,g]

theorem restores (c : Channel) (r : Bool) (b : Option Bool) : recover c r (name r b)=b := by
  cases c <;> cases r <;> cases b with
  | none => rfl
  | some a => cases a <;> rfl

def receive (q : Queue.Panel) (j : Nat) (x : Row) (lost : Channel) (k : Channel → Nat) :=
  recover lost (reference q j) (readAt q j x k)

theorem received (lost : Channel) (k : Channel → Nat) :
    receive q j (q.deck j w) lost k=w.head? := by
  rw [receive,delayed,restores]

end Rule30.DoubleRelay.Bobbin.Track.Retry
