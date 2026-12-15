import Rule30.WatchHeadRelayStream

/-!
The crossing correction can be streamed too. Its low part depends
only on two finite calendar offsets. When wrapping to an earlier
offset, borrow through the next pop bit. The copied high part is
unmodified.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)

def low (h a b : Nat) := if a≤b then b-a else 2^h+b-a
def middle (h r a b : Nat) := if a≤b then 2^(r-h) else 2^(r-h)-1

def adjust (h r a b : Nat) (f : Nat → Bool) (i : Nat) :=
  if i<h then (low h a b).testBit i else
  if i≤r then decide (a>b) ^^ decide (i=r) else f i

theorem adjustment {h r a b : Nat} (s : h≤r) (l : a<2^h) (u : b<2^h) :
    low h a b<2^h ∧
    2^h*middle h r a b+low h a b=2^r+b-a ∧ 2^r+b-a<2^(r+1) := by
  have g : 2^h≤2^r := Nat.pow_le_pow_right (by decide) s
  have e : 2^h*2^(r-h)=2^r := by rw [←Nat.pow_add,Nat.add_sub_of_le s]
  rw [Nat.pow_succ,middle,low]
  split
  · rw [e];omega
  rw [Nat.mul_sub,e,Nat.mul_one];omega

theorem correcting {h r a b : Nat} (s : h≤r) (l : a<2^h) (u : b<2^h) (k i : Nat) :
    (2^(r+1)*k+2^r+b-a).testBit i=
      adjust h r a b (2^(r+1)*k+2^r).testBit i := by
  obtain ⟨f,e,v⟩ := adjustment s l u
  have g : 2^h≤2^r := Nat.pow_le_pow_right (by decide) s
  have y : 2^r<2^(r+1) := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
  rw [show 2^(r+1)*k+2^r+b-a=2^(r+1)*k+(2^r+b-a) by omega,
    Nat.testBit_two_pow_mul_add _ v,adjust]
  by_cases t : i≤r
  · rw [if_pos (by omega : i<r+1),←e,Nat.testBit_two_pow_mul_add _ f i,if_pos t]
    split
    · rfl
    rename_i h'
    rw [middle]
    split
    · rw [Nat.testBit_two_pow,decide_eq_false (by omega : ¬a>b),Bool.false_xor,
        Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : a>b),Bool.true_xor]
    by_cases k : i=r
    · rw [decide_eq_true k,decide_eq_false (by omega)];rfl
    rw [decide_eq_false k,decide_eq_true (by omega)];rfl
  rw [if_neg (by omega : ¬i<r+1),if_neg (by omega : ¬i<h),if_neg t,
    Nat.testBit_two_pow_mul_add _ y,if_neg (by omega)]

theorem high (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    let r := origin p u j
    ∃ k, wait p u j b w=2^(r+1)*k+2^r := by
  let r := origin p u j
  let d := 31-HeadRom.digit b w.head?
  have f := HeadRom.digits b w.head?
  have e : d=2*(d/2)+1 := by unfold d;omega
  have g : r+1≤HeadBeacon.paste (base p u j (b::w)) := by
    rw [base,HeadBeacon.offset (padding p u j)]
    unfold r;omega
  obtain ⟨y,v⟩ := Nat.pow_dvd_pow 2 g
  let c := HeadRom.count w (emit p j b)
  refine ⟨y*c+d/2,?_⟩
  rw [splitTime,v]
  change 2^(r+1)*y*c+2^r*d=2^(r+1)*(y*c+d/2)+2^r
  have l : 2^r*d=2^(r+1)*(d/2)+2^r := by rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,←e]
  rw [l,Nat.mul_add (2^(r+1)),←Nat.mul_assoc (2^(r+1)) y,Nat.add_assoc]

theorem adjusted (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (i : Nat) :
    (elapsed p u j b w).testBit i=
      adjust (HeadBeacon.order (capacity (length p))) (origin p u j)
        (offset (length p) j) (offset (length p) (j+1)) (wait p u j b w).testBit i := by
  obtain ⟨k,e⟩ := high p u j b w
  rw [elapsed,e]
  exact correcting (Nat.le_trans (granularity p u) (Nat.le_of_lt (padding p u j)))
    (limit (live p) j) (limit (live p) (j+1)) k i

end Rule30.HeadRelay
