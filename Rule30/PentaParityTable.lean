import Rule30.HiddenTileIvyTape

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

def rule : Nat → Word
  | 0 => [false]
  | 1 => [false,false]
  | 2 => [true]
  | _ => [false,false,false,true]

def source : CTS.Program where
  size := 4
  positive := by decide
  rules i := rule i.val

def out (i : Nat) : Word → Word
  | [] => []
  | b::x => (if b then rule (i%4) else []) ++ out (i+1) x

theorem emit (i : Nat) : table source i=rule (i%4) := rfl

theorem sweep (h : line source w t=v++u) :
    line source w (t+v.length)=u++out t v := by
  induction v generalizing u t with
  | nil => simpa [out] using h
  | cons b v ih =>
    have e : line source w (t+1)=v++(u++(if b then rule (t%4) else [])) := by
      rw [tick,h,emit]
      cases b <;> simp [takeOne,List.append_assoc]
    rw [List.length_cons,show t+(v.length+1)=t+1+v.length by omega,ih e,out,List.append_assoc]

theorem flush (h : line source w t=v) :
    line source w (t+v.length)=out t v := sweep (u:=[]) (by rw [h,List.append_nil])

theorem out_append (t : Nat) (v u : Word) :
    out t (v++u)=out t v++out (t+v.length) u := by
  induction v generalizing t with
  | nil => simp [out]
  | cons b v ih =>
    rw [List.cons_append,out,out,ih,List.length_cons,List.append_assoc,
      show t+1+v.length=t+(v.length+1) by omega]

def zeros (n : Nat) := List.replicate n false

@[simp] theorem zeros_len (n : Nat) : (zeros n).length=n := List.length_replicate

theorem zeros_out (t n : Nat) : out t (zeros n)=[] := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,out,if_neg (by decide),List.nil_append]
    exact ih _

def count : Word → Nat
  | [] => 0
  | b::v => b.toNat+count v

def neg (w : Word) := w.map Bool.not

theorem complementary (w : Word) : count w+count (neg w)=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [count,neg,List.map_cons,count,List.length_cons]
    unfold neg at ih
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega

def bank : Word → Word
  | [] => []
  | b::w => false::b::false::false::bank w

@[simp] theorem bank_len (w : Word) : (bank w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [bank,List.length_cons,ih];omega

end Rule30.Penta.Parity
