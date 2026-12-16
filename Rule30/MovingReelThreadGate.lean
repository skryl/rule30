import Rule30.MovingReelThread

/-!
A short clipping certificate for one 39-tick block. The unknown
east neighbor may have either value independently at every tick.
The optional diagnostic inverts just the output at time eight.
-/
namespace Rule30.MovingReel.Thread
open March (joined cropped dedup)
open March.Fifo (trim)
open Center.Reverse (word)
open Center (driven)

def cuts (b d : Bool) : Nat :=
  match b,d with
  | false,false => 0x2379c20f1a
  | false,true => 0x52704b559a
  | true,false => 0x52704b55c6
  | true,true => 0x2379c20fe0

def edit (d : Bool) (t x : Nat) := if t=8 ∧ d=true then x ^^^ 2^18 else x
def choices (b d : Bool) (t w x : Nat) :=
  let y := edit d t x
  [driven y (west.testBit t)%2^(trim (cuts b d) t w),
   driven (y+2^w) (west.testBit t)%2^(trim (cuts b d) t w)]

def allowed (b : Bool) (t w x : Nat) :=
  decide ((west.testBit t=true ∨ x.testBit 0=east.testBit t) ∧
    (t=7 → 19<w ∧ x.testBit 19=(!b)) ∧ (t=8 → 18<w ∧ x.testBit 18=b))

def verify (b d : Bool) (t w : Nat) : Nat → List Nat → Bool
  | 0,s => decide (5≤w) && s.all (fun x=>x%2^5 == token (b ^^ d))
  | k+1,s => s.all (allowed b t w) && verify b d (t+1) (trim (cuts b d) t w)
      k (s.flatMap (choices b d t w)).eraseDups

def Inside (b d : Bool) (z : Row) (t : Nat) :=
  ∃w s,word z (-19) w∈s ∧ verify b d t w (39-t) s=true

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem checked (b d : Bool) : verify b d 0 23 39 [head+2^18*token b]=true := by
  cases b <;> cases d <;> decide +kernel

variable {z : Row} {b d : Bool} {t w : Nat}

theorem toggleWord (z : Row) (l : 18<w) :
    word (toggle z) (-19) w=(word z (-19) w ^^^ 2^18) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i<w
  · rw [Center.word_bit _ _ h,Center.word_bit _ _ h,toggle]
    by_cases e : i=18
    · subst i;simp
    rw [if_neg (by omega),decide_eq_false (by omega)]
    simp
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short (toggle z) (-19) w),
    ←Nat.mod_eq_of_lt (Center.Reverse.short z (-19) w),Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow,decide_eq_false h,decide_eq_false (by omega : ¬18=i)]
  simp

theorem update (z : Row) (l : t=8 → 18<w) :
    word (act d t z) (-19) w=edit d t (word z (-19) w) := by
  rw [act,edit]
  split
  · rename_i e
    exact toggleWord z (l e.1)
  rfl

theorem state {n w : Nat} {s : List Nat}
    (g : word z (-19) w∈s) (e : verify b d t w (n+1) s=true) :
    (west.testBit t=true ∨ z (-19)=east.testBit t) ∧
    (t=7 → z 0=(!b)) ∧ (t=8 → z (-1)=b) ∧ (t=8 → 18<w) ∧ 0<w := by
  rw [verify,Bool.and_eq_true] at e
  have h := List.all_eq_true.mp e.1 _ g
  unfold allowed at h
  have f := of_decide_eq_true h
  have r : 5≤w := by
    have aux {k v i : Nat} {a : List Nat} (x : verify b d i v k a=true) : 5≤v := by
      induction k generalizing i v a with
      | zero => rw [verify,Bool.and_eq_true] at x;exact of_decide_eq_true x.1
      | succ k ih =>
        rw [verify,Bool.and_eq_true] at x
        have m := ih x.2
        unfold trim at m
        split at m <;> omega
    have m := aux e.2
    unfold trim at m
    split at m <;> omega
  refine ⟨?_,?_,?_,fun q=>(f.2.2 q).1,by omega⟩
  · have v := f.1
    rw [Center.word_bit _ _ (by omega : 0<w)] at v
    exact v
  · intro a
    have v := (f.2.1 a).2
    rw [Center.word_bit _ _ (f.2.1 a).1] at v
    exact v
  intro a
  have v := (f.2.2 a).2
  rw [Center.word_bit _ _ (f.2.2 a).1] at v
  exact v

end Rule30.MovingReel.Thread
