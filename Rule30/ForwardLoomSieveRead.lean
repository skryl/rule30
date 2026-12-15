import Rule30.ForwardLoomSieveSource

/-! Recover the input from literal offsets and length alone. -/
namespace Rule30.ForwardLoom.Sieve

def findDepth (N : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if size (n+1)=N then n+1 else findDepth N n

def depth (w : Bits) := findDepth w.length w.length
def pick : Nat → Bits → Bits
  | 0, _ => []
  | n+1, w => w.headD false :: pick n (w.drop 24)

def oneField (d : Nat) (w : Bits) := pick (width d) (w.drop 24)
def otherField (d : Nat) (w : Bits) :=
  (pick (width d) (w.drop (24+24*width d))).map (!·)
def flag (w : Bits) := w[w.length-22]?.getD false

theorem growing {d m : Nat} (l : d<m) : size d<size m := by
  have a := Nat.pow_le_pow_right (show 0<3 by decide) (show d+1≤m from l)
  have b := Nat.pow_le_pow_right (show 0<2 by decide) (show d+1≤m from l)
  rw [Nat.pow_succ] at a b
  have z := Nat.two_pow_pos d
  unfold size width
  omega

theorem find (d n : Nat) (l : d≤n) : findDepth (size d) n=d := by
  induction n with
  | zero => rw [show d=0 by omega];rfl
  | succ n ih =>
    rw [findDepth]
    rcases Nat.lt_or_eq_of_le l with h|rfl
    · rw [if_neg (Nat.ne_of_gt (growing h)),ih (by omega)]
    rw [if_pos rfl]

theorem copy (u v : Bits) : pick u.length (u.flatMap unit++v)=u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,pick,
      show List.drop 24 (unit b++(u.flatMap unit++v))=u.flatMap unit++v from rfl,ih]
    rfl

variable {d : Nat} {u v : Bits} (h : Fits d u v) (b : Bool)
include h

theorem recovered : depth (raw d u v b)=d := by
  have z := Nat.lt_two_pow_self (n:=d)
  rw [depth,length h b,find]
  unfold size;omega

theorem masks :
    oneField d (raw d u v b)=u ∧ otherField d (raw d u v b)=v := by
  have e : raw d u v b=unit true++(u.flatMap unit++((v.map (!·)).flatMap unit++
      (tail (2^d)++token (mode b)))) := by
    simp [raw,body,loose,List.flatMap_append,List.append_assoc]
  rw [e,oneField,otherField,←List.drop_drop,
    show ∀ r : Bits,List.drop 24 (unit true++r)=r from fun _ => rfl,
    show 24*width d=(u.flatMap unit).length by rw [(write_units _).1,h.1],
    List.drop_left]
  constructor
  · rw [←h.1];exact copy _ _
  rw [show width d=(v.map (!·)).length by rw [List.length_map,h.2],copy]
  simp [Function.comp_def]

omit h in
theorem flagAt : flag (raw d u v b)=b := by
  have e : (raw d u v b).length-22=(body d u v).length+2 := by
    rw [raw,List.length_append,mode_size];omega
  rw [flag,e,raw,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  cases b <;> rfl

end Rule30.ForwardLoom.Sieve
