import Rule30.MovingReelSand

/-!
Halve once and substitute once. The first phase is always zero,
including after a carry. Erasure leaves only zeros.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (machine thin emit emit_zeros)
open DoubleRelay.Bobbin.Weave (State)

def place (u : Word) (b : Bool) := west u-b.toNat
def raw (u : Word) (a b : Bool) := blank (place u b)++picked a b++blank (east u)
def dead (u : Word) := west u+2+east u

private theorem copies (m n : Nat) :
    List.replicate (m+n) false=List.replicate m false++List.replicate n false := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem align (u : Word) (b : Bool) :
    west (b::u)=4*place u b+2*b.toNat := by
  have := positive u
  rw [place,west]
  cases b <;> simp [Bool.toNat] <;> omega

theorem body (n : Nat) (a b : Bool) :
    lane (blank (2*b.toNat)++tile a++blank (4*n+2*b.toNat))=picked a b++blank n := by
  cases b
  · change lane (tile a++blank (4*n))=[a,!a]++blank n
    cases a <;> simp only [tile,payload,if_true,Bool.false_eq_true,if_false,
      Bool.not_true,Bool.not_false,List.cons_append,List.nil_append,four] <;>
      rw [last]
  change lane ([false,false]++tile a++(false::false::blank (4*n)))=[false,!a,false]++blank n
  cases a <;> simp only [tile,payload,if_true,Bool.false_eq_true,if_false,
    Bool.not_true,Bool.not_false,List.cons_append,List.nil_append,four] <;> rw [last]

theorem select (u : Word) (a b : Bool) : lane (tape (b::u) a)=raw u a b := by
  rw [tape,frame,align,east,show blank (4*place u b+2*b.toNat)=
    blank (4*place u b)++blank (2*b.toNat) by simp only [blank,copies],
    List.append_assoc,List.append_assoc,head,←List.append_assoc,body,raw,List.append_assoc]

theorem step (u : Word) (a b : Bool) :
    device.state (state (b::u) a) 2=(false,(raw u a b).flatMap (emit payload)) := by
  rw [state,two,select]
  rw [width,List.length_cons,Nat.pow_succ,←Nat.mul_assoc]
  omega

theorem write (u : Word) (a b : Bool) :
    (raw u a b).flatMap (emit payload)=
      if a && b then blank (dead u) else tape u (a || b) := by
  rw [raw,List.flatMap_append,List.flatMap_append,blank,blank,emit_zeros,emit_zeros]
  have f : west u=place u true+1 := by
    have := positive u
    rw [place];simp [Bool.toNat];omega
  cases a <;> cases b
  · rfl
  · rw [tape,frame,blank,blank,f]
    rw [show List.replicate (place u true+1) false=
        List.replicate (place u true) false++[false] by rw [copies];rfl,
      List.append_assoc,List.append_assoc,List.append_assoc (List.replicate (place u true) false)]
    rfl
  · rfl
  change _=blank (dead u)
  rw [dead,f,blank,copies,copies,copies,
    List.append_assoc (List.replicate (place u true) false) (List.replicate 1 false)]
  rfl

theorem result (u : Word) (a b : Bool) :
    device.state (state (b::u) a) 2=
      if a && b then (false,blank (dead u)) else state u (a || b) := by
  rw [step,write]
  split <;> rfl

end Rule30.MovingReel.Sand
