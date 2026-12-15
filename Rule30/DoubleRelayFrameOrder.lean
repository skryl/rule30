import Rule30.DoubleRelayFrameRecord

/-!
A nonempty canonical upper suffix ends in one. Its top credit
block therefore has a last unit at a known position. Whenever
there is no upper suffix, the next instruction is judgment.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Fixed (Bits)
open Blocks (Order work center give)

inductive Peak : Bits → Prop where
  | one : Peak [true]
  | more {bs : Bits} (b : Bool) (h : Peak bs) : Peak (b::bs)

def trim : Bits → Bits
  | [] => []
  | b::bs =>
    let t := trim bs
    if b=false ∧ t=[] then [] else b::t

def normalized : Bits → Bits
  | [] => [false]
  | b::bs => b::trim bs

def debit : Bits → Nat → List Role
  | [],_ => []
  | b::bs,j => List.replicate j (.debit b)++debit bs (2*j)

def credit : Bits → Nat → List Role
  | [],_ => []
  | b::bs,j =>
    if bs=[] then List.replicate (j-1) (.credit b)++[.last]
    else List.replicate j (.credit b)++credit bs (2*j)

def levels : Bits → List Role
  | [] => []
  | b::bs => debit bs 1++(.bias b::(credit bs 1++levels bs))

def plan (bs : Bits) := levels bs++[.judge]

variable {bs : Bits}

theorem Peak.nonempty (h : Peak bs) : bs≠[] := by cases h <;> simp

theorem Peak.pos (h : Peak bs) : 0<value bs := by
  induction h with
  | one => decide
  | more b _ ih => rw [value];omega

theorem peak (bs : Bits) : trim bs=[] ∨ Peak (trim bs) := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    rw [trim]
    rcases ih with e|e
    · rw [e];cases b
      · exact Or.inl (by simp)
      exact Or.inr (by simpa using Peak.one)
    rw [if_neg (fun h => e.nonempty h.2)]
    exact Or.inr (.more _ e)

theorem trimValue (bs : Bits) : value (trim bs)=value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [trim]
    split
    · rename_i h
      rw [value,value,←ih,h.1,h.2];rfl
    rw [value,ih,value]

theorem normal (bs : Bits) : value (normalized bs)=value bs := by
  cases bs with
  | nil => rfl
  | cons b bs => rw [normalized,value,trimValue,value]

theorem present (bs : Bits) :
    ∃ b rs, normalized bs=b::rs ∧ (rs=[] ∨ Peak rs) := by
  cases bs with
  | nil => exact ⟨false,[],rfl,.inl rfl⟩
  | cons b bs => exact ⟨b,trim bs,rfl,peak bs⟩

theorem groups (b : Bool) (j : Nat) :
    parts (List.replicate j (.debit b))=List.replicate (if b then j else 0) work ∧
    parts (List.replicate j (.credit b))=List.replicate (if b then j else 0) give := by
  induction j with
  | zero => cases b <;> exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [List.replicate_succ,List.replicate_succ,card,card,ih.1,ih.2]
    cases b <;> exact ⟨rfl,rfl⟩

theorem debits (bs : Bits) (j : Nat) :
    parts (debit bs j)=List.replicate (value bs*j) work := by
  induction bs generalizing j with
  | nil => simp [debit,value,parts]
  | cons b bs ih =>
    rw [debit,join,(groups b _).1,ih,Blocks.appendRun,Blocks.radix]

theorem credits (h : Peak bs) (j : Nat) (l : 0<j) :
    parts (credit bs j)=List.replicate (value bs*j-1) give++[Blocks.last] := by
  induction h generalizing j with
  | one =>
    rw [credit,if_pos rfl,join,(groups true _).2,show value [true]=1 by rfl,Nat.one_mul]
    rfl
  | @more bs b h ih =>
    rw [credit,if_neg h.nonempty,join,(groups b _).2,ih _ (by omega),←List.append_assoc,
      Blocks.appendRun,Blocks.radix]
    have v := Nat.mul_pos h.pos (show 0<2*j by omega)
    rw [show (if b then j else 0)+(value bs*(2*j)-1)=
      (if b then j else 0)+value bs*(2*j)-1 by omega]

theorem unfoldPlan (b : Bool) (bs : Bits) :
    plan (b::bs)=debit bs 1++(.bias b::(credit bs 1++plan bs)) := by
  simp [plan,levels]

theorem ordered (b : Bool) (bs : Bits) (h : bs=[] ∨ Peak bs) :
    Order (.debit 0 (value bs) b) (parts (plan (b::bs))) := by
  induction bs generalizing b with
  | nil => exact Blocks.earnAll 0 0 b .stop
  | cons c bs ih =>
    have p := h.resolve_left (by simp)
    have v : bs=[] ∨ Peak bs := by
      cases p with
      | one => exact .inl rfl
      | more _ u => exact .inr u
    rw [unfoldPlan,join,debits,Nat.mul_one,card,join,credits p 1 (by decide),Nat.mul_one,
      List.append_assoc]
    change Order _ (List.replicate _ work++center b::(List.replicate _ give++
      Blocks.last::parts (plan (c::bs))))
    apply Blocks.earnAll
    have g := ih c v
    have t := Fixed.tailValue c bs
    rw [show Part.debit 0 (value bs) c=Part.debit 0 (value (c::bs)/2) (Wire.low (value (c::bs))) by
      rw [t.1,t.2]] at g
    rw [Nat.zero_add]
    cases e : value (c::bs) with
    | zero => have := p.pos;omega
    | succ k =>
      rw [e] at g
      exact Blocks.giveAll k 0 g

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
