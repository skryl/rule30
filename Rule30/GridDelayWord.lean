import Rule30.ForwardLoomBalanceCompare

/-!
A pulse writes successive prefix parities into its delay. The literal
input supplies turns, never the parities. The second half of the writer
balances the number of turns and restores the incoming bit. The query
uses literal bits and never turns the pulse.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave

abbrev Word := List Bool

def carry (s b : Bool) := if b then !s else s

def digits : Bool → Word → Word
  | _, [] => []
  | s, b::x => carry s b::digits (carry s b) x

def changes : Bool → Word → Word
  | _, [] => []
  | s, b::x => (s ^^ b)::changes b x

theorem inverse (s : Bool) (x : Word) : changes s (digits s x)=x := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih =>
    rw [digits,changes,ih]
    cases b <;> cases s <;> rfl

theorem onto (s : Bool) (x : Word) : digits s (changes s x)=x := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih =>
    rw [changes,digits,show carry s (s ^^ b)=b by cases s <;> cases b <;> rfl,ih]

@[simp] theorem digit_length (s : Bool) (x : Word) : (digits s x).length=x.length := by
  induction x generalizing s <;> simp only [digits,List.length_cons, *]

@[simp] theorem change_length (s : Bool) (x : Word) : (changes s x).length=x.length := by
  induction x generalizing s <;> simp only [changes,List.length_cons, *]

def pack : Word → Nat
  | [] => 0
  | b::x => b.toNat+2*pack x

def limit : Nat → Nat
  | 0 => 0
  | n+1 => 1+2*limit n

theorem capacity (n : Nat) : limit n+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [limit,Nat.pow_succ,←ih]; omega

theorem large (n : Nat) : n≤limit n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [limit]; omega

theorem bounded (x : Word) : pack x≤limit x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    rw [pack,List.length_cons,limit]
    cases b <;> simp <;> omega

theorem unique {x y : Word} (h : x.length=y.length) : pack x=pack y ↔ x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [pack,pack,List.cons.injEq,←ih h]
      cases b <;> cases c <;> simp <;> omega

def lead (b : Bool) : Script := if b then [none] else []
def close (b : Bool) : Script := if b then [none] else [none,none]
def tests (b : Bool) (m : Nat) : Script := List.replicate m (some b)

def write (a : Bool) : Nat → Word → Script
  | _, [] => []
  | m, b::x => lead b ++ tests a m ++ write a (2*m) x ++ close b

def ask : Nat → Word → Script
  | _, [] => []
  | m, b::x => tests b m ++ ask (2*m) x

theorem value_add (u v : Script) (s : Bool) :
    value (u++v) s=value v (value u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,value,value,ih]

theorem trials_add (u v : Script) : trials (u++v)=trials u+trials v := by
  induction u with
  | nil => simp [trials]
  | cons b u ih =>
    cases b <;> rw [List.cons_append,trials,trials,ih] <;> omega

theorem flips_add (u v : Script) :
    Scale.flips (u++v)=Scale.flips u+Scale.flips v := by
  induction u with
  | nil => simp [Scale.flips]
  | cons b u ih =>
    cases b <;> rw [List.cons_append,Scale.flips,Scale.flips,ih] <;> omega

theorem sample (b s : Bool) (m : Nat) :
    value (tests b m) s=s ∧ score (tests b m) s=m*points (some b) s ∧
    trials (tests b m)=m ∧ Scale.flips (tests b m)=0 := by
  induction m with
  | zero => simp [tests,value,score,trials,Scale.flips]
  | succ m ih =>
    rw [show tests b (m+1)=some b::tests b m from List.replicate_succ,
      trials,Scale.flips,value,score,update,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,Nat.succ_mul]
    simp [Nat.add_comm]

theorem zero_lead (b s : Bool) : score (lead b) s=0 := by cases b <;> rfl
theorem zero_close (b s : Bool) : score (close b) s=0 := by cases b <;> rfl
theorem first (b s : Bool) : value (lead b) s=carry s b := by cases b <;> rfl

theorem restore (a s : Bool) (m : Nat) (x : Word) : value (write a m x) s=s := by
  induction x generalizing m s with
  | nil => rfl
  | cons b x ih =>
    rw [write,value_add,value_add,value_add,first,(sample ..).1,ih]
    cases b <;> cases s <;> rfl

theorem tally (a s : Bool) (m : Nat) (x : Word) :
    score (write a m x) s =
      if a then m*pack (digits s x) else m*limit x.length-m*pack (digits s x) := by
  induction x generalizing m s with
  | nil => simp [write,score,pack,digits,limit]
  | cons b x ih =>
    have z := Nat.mul_le_mul_left (2*m) (bounded (digits (carry s b) x))
    rw [digit_length] at z
    rw [write,Balance.add,zero_close,Balance.add,Balance.add,zero_lead,value_add,first,
      (sample ..).1,(sample ..).2.1,ih,digits,pack,List.length_cons,limit]
    simp only [Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_assoc]
    cases a <;> cases e : carry s b <;> rw [e] at z <;>
      simp [points,Nat.mul_assoc] at z ⊢ <;> omega

theorem geometry (a : Bool) (m : Nat) (x : Word) :
    trials (write a m x)=m*limit x.length ∧ Scale.flips (write a m x)=2*x.length := by
  induction x generalizing m with
  | nil => simp [write,trials,Scale.flips,limit]
  | cons b x ih =>
    obtain ⟨p,q⟩ := ih (2*m)
    have t := (sample a false m).2.2
    simp only [write,trials_add,flips_add,p,q,t.1,t.2,List.length_cons,
      limit,Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_assoc]
    cases b <;> simp [lead,close,trials,Scale.flips] <;> omega

theorem request (m : Nat) (x : Word) :
    score (ask m x) false+m*pack x=m*limit x.length ∧
    trials (ask m x)=m*limit x.length ∧ Scale.flips (ask m x)=0 := by
  induction x generalizing m with
  | nil => simp [ask,score,trials,Scale.flips,pack,limit]
  | cons b x ih =>
    obtain ⟨a,p,q⟩ := ih (2*m)
    obtain ⟨d,e,f,g⟩ := sample b false m
    rw [Nat.mul_assoc,Nat.mul_assoc] at a
    simp only [ask,Balance.add,d,e,trials_add,flips_add,p,q,f,g,List.length_cons,
      pack,limit,Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_assoc]
    cases b <;> simp [points] <;> omega

end Rule30.Grid.DelayWord
