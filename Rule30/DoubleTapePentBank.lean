import Rule30.DoubleTapePentArithmetic

/-!
A stationary handoff every two bits. The same transfer law holds
across arbitrarily many such cuts. The label on failure specifies
the first active subtraction which borrowed at the top of the word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
open Two.Feedback
open Five.Fourth (Flags flags)
open Limb (failed)
set_option Elab.async false

theorem failure (q : State) (v : Nat) : failed q v=4 ↔ q.val≤v := by
  rw [failed]
  split
  · simp [*]
  rename_i a
  apply iff_of_false _ a
  split
  · decide
  split
  · split <;> decide
  intro h
  rw [Fin.ext_iff,show (4:State).val=4 by rfl] at h
  simp only at h
  omega

theorem request (v : Nat) : (failed 4 v).val=min v 4 := by
  rw [failed,show (4:State).val=4 by rfl]
  split
  · rw [show (4:State).val=4 by rfl];omega
  rw [if_neg (by decide),if_neg (by decide)]

structure Bank where
  limb : Nat → Limb
  more : Nat

namespace Bank

def n (u : Bank) := u.more+1
def lower (u : Bank) : Nat → List Bool
  | 0 => []
  | i+1 => u.lower i++(u.limb i).bits
def bits (u : Bank) := u.lower u.n
def amount (u : Bank) := value u.bits
def modulus (u : Bank) := 2^u.bits.length
def time (u : Bank) := 8756*u.n
def script (u : Bank) : Stream := fun i => (u.limb i).loop (decide (i=0))
def state (u : Bank) (q : State) := Stream.state u.script q
def next (u : Bank) (q : State) := u.state q u.n
def row (x : Row) (j : Nat) := run x (8756*j)

theorem length (u : Bank) (j : Nat) : (u.lower j).length=2*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lower,List.length_append,Limb.bits,List.length_cons,List.length_nil,ih,Nat.mul_succ]

theorem duration (u : Bank) (i : Nat) : (u.script i).period=8756 := Limb.period _ _

theorem clock (u : Bank) (i : Nat) : Stream.clock u.script i=8756*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,u.duration,Nat.mul_succ]

theorem step (u : Bank) (q : State) (i : Nat) :
    u.state q (i+1)=(u.limb i).next (decide (i=0)) (u.state q i) := Limb.returns _ _ _

theorem carried (u : Bank) (q : State) (i : Nat) :
    flags (stage (decide (i=0))) (u.state q i)=(flags 0 q).outgoing (u.lower i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [u.step,lower,(Flags.append _ _ _).2.2.2.2,←ih]
    exact Limb.outgoing _ _ _

private theorem plus (u v : List Bool) :
    value (u++v)=value u+2^u.length*value v := by
  induction u with
  | nil => simp [value,Five.PairLatch.value]
  | cons d u ih =>
    rw [List.cons_append,value,Five.PairLatch.value,Five.PairLatch.value,List.length_cons,
      Nat.pow_succ,Nat.mul_right_comm]
    unfold value at ih
    omega

theorem answer (u : Bank) (q : State) (i : Nat) :
    u.state q (i+1)=failed q (value (u.lower (i+1))) := by
  induction i with
  | zero => rw [u.step];exact Limb.initial _ _
  | succ i ih =>
    rw [u.step,decide_eq_false (by omega : ¬i+1=0),Limb.high,lower,plus,ih]
    split
    · rename_i e
      simp only [e,Nat.mul_zero,Nat.add_zero]
    rename_i e
    symm
    apply (failure _ _).mpr
    have h : 4≤2^(u.lower (i+1)).length := by
      rw [u.length]
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤2*(i+1))
    have a := Nat.mul_le_mul_left (2^(u.lower (i+1)).length)
      (show 1≤value (u.limb (i+1)).bits by omega)
    rw [Nat.mul_one] at a
    omega

theorem completed (u : Bank) (q : State) : u.next q=failed q u.amount := u.answer _ u.more

theorem success (u : Bank) (q : State) : u.next q=4 ↔ q.val≤u.amount := by
  rw [u.completed,failure]

theorem chosen (u : Bank) : (u.next 4).val=min u.amount 4 := by rw [u.completed,request]

def samples (x : Row) (f : Limb.Tap) : Nat → List Bool
  | 0 => []
  | i+1 => samples x f i++Limb.observed (decide (i=0)) (row x i) f

def word (u : Bank) (x : Row) (f : Limb.Tap) := samples x f u.n
def trace (u : Bank) (x : Row) (q : State) (k : Nat) :=
  ∀ j<k, (u.limb j).Trace (decide (j=0)) (row x j) (u.state q j)

variable {u : Bank} {x : Row} {q : State} {i : Nat}

theorem measured (h : u.trace x q i) :
    let r := flags 0 q
    samples x Five.Fourth.source i=u.lower i ∧
    samples x (Limb.write 0) i=r.first (u.lower i) ∧
    samples x (Limb.write 1) i=r.second (u.lower i) ∧
    samples x (Limb.write 2) i=r.third (u.lower i) ∧
    samples x (Limb.write 3) i=r.fourth (u.lower i) := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (fun j l => h j (by omega))
    have z := h i (by omega)
    obtain ⟨k,l,m,t,_⟩ := Flags.append (flags 0 q) (u.lower i) (u.limb i).bits
    simp only [samples,a,b,c,d,e,z.input,z.first,z.second,z.third,z.fourth,
      u.carried,lower,k,l,m,t]
    simp

theorem written (h : u.trace x q u.n) :
    let r := flags 0 q
    u.word x Five.Fourth.source=u.bits ∧
    u.word x (Limb.write 0)=r.first u.bits ∧
    u.word x (Limb.write 1)=r.second u.bits ∧
    u.word x (Limb.write 2)=r.third u.bits ∧
    u.word x (Limb.write 3)=r.fourth u.bits := measured h

theorem charged (h : u.trace x q u.n) :
    (value (u.word x (Limb.write 3))+q.val)%u.modulus=u.amount := by
  rw [(written h).2.2.2.2,←Five.Fourth.charge q]
  exact Flags.difference _ _

theorem stream (u : Bank) (q : State) :
    let x := Stream.input u.script q
    u.trace x q u.n ∧ Pent.read (run x u.time)=u.next q := by
  refine ⟨?_,?_⟩
  · intro j _
    have a := (Stream.execute u.script q j).1
    rw [u.clock] at a
    exact (Limb.send (u:=u.limb j) (low:=decide (j=0)) a.prepared a.2).1
  rw [time,←u.clock,Stream.read]
  rfl

end Bank
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
