import Rule30.MovingReelThreadPair

/-!
A short clipping certificate for one 39-tick block. The unknown
east neighbor may have either value independently at every tick.
The optional diagnostic inverts just the output at raw tick 25.
-/
namespace Rule30.MovingReel.ThreadPair
open March (joined cropped dedup)
open March.Fifo (trim)
open Center.Reverse (word)
open Center (driven)

def cuts (b : Slot) (d : Bool) : Nat :=
  match b,d with
  | .low,false => 0x3fc0000ebf
  | .low,true => 0x73906bae89
  | .first,false => 0x739c15641e
  | .first,true => 0x3984081c7f
  | .second,false => 0x1fc9903033
  | .second,true => 0x1f99903033
  | .both,false => 0x1f4084e4f3
  | .both,true => 0x3f468064f3
  | .spare,false => 0x48701e347b
  | .spare,true => 0x3984081c3f

def edit (d : Bool) (t x : Nat) := if t=25 ∧ d=true then x ^^^ 2^11 else x
def choices (b : Slot) (d : Bool) (t w x : Nat) :=
  let y := edit d t x
  [driven y (west.testBit t)%2^(trim (cuts b d) t w),
   driven (y+2^w) (west.testBit t)%2^(trim (cuts b d) t w)]

def allowed (b : Slot) (t w x : Nat) :=
  decide ((west.testBit t=true ∨ x.testBit 0=east.testBit t) ∧
    (t=17 → 11<w ∧ x.testBit 11=front b) ∧
    (t=24 → 12<w ∧ x.testBit 12=(!(front b))) ∧ (t=25 → 11<w ∧ x.testBit 11=front b))

def verify (b : Slot) (d : Bool) (t w : Nat) : Nat → List Nat → Bool
  | 0,s => decide (size (turn b d)≤w) && s.all (fun x=>x%2^size (turn b d) == token (turn b d))
  | k+1,s => s.all (allowed b t w) && verify b d (t+1) (trim (cuts b d) t w)
      k (s.flatMap (choices b d t w)).eraseDups

def Inside (b : Slot) (d : Bool) (z : Row) (t : Nat) :=
  ∃w s,word z (-19) w∈s ∧ verify b d t w (39-t) s=true

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

theorem checked (b : Slot) (d : Bool) : verify b d 0 (18+size b) 39 [head+2^18*token b]=true := by
  cases b <;> cases d <;> decide +kernel

variable {z : Row} {b : Slot} {d : Bool} {t w : Nat}

theorem toggleWord (z : Row) (l : 11<w) :
    word (toggle z) (-19) w=(word z (-19) w ^^^ 2^11) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i<w
  · rw [Center.word_bit _ _ h,Center.word_bit _ _ h,toggle]
    by_cases e : i=11
    · subst i;simp
    rw [if_neg (by omega),decide_eq_false (by omega)]
    simp
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short (toggle z) (-19) w),
    ←Nat.mod_eq_of_lt (Center.Reverse.short z (-19) w),Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow,decide_eq_false h,decide_eq_false (by omega : ¬11=i)]
  simp

theorem update (z : Row) (l : t=25 → 11<w) :
    word (act d t z) (-19) w=edit d t (word z (-19) w) := by
  rw [act,edit]
  split
  · rename_i e
    exact toggleWord z (l e.1)
  rfl

theorem state {n w : Nat} {s : List Nat}
    (g : word z (-19) w∈s) (e : verify b d t w (n+1) s=true) :
    (west.testBit t=true ∨ z (-19)=east.testBit t) ∧
    (t=17 → z (-8)=front b) ∧ (t=24 → z (-7)=(!(front b))) ∧
    (t=25 → z (-8)=front b) ∧ (t=25 → 11<w) := by
  rw [verify,Bool.and_eq_true] at e
  have h := List.all_eq_true.mp e.1 _ g
  unfold allowed at h
  have f := of_decide_eq_true h
  have r : 0<w := by
    have aux {k v i : Nat} {a : List Nat} (x : verify b d i v k a=true) : 0<v := by
      induction k generalizing i v a with
      | zero =>
        rw [verify,Bool.and_eq_true] at x
        exact Nat.lt_of_lt_of_le (show 0<size (turn b d) by cases turn b d <;> decide)
          (of_decide_eq_true x.1)
      | succ k ih =>
        rw [verify,Bool.and_eq_true] at x
        have m := ih x.2
        unfold trim at m
        split at m <;> omega
    have m := aux e.2
    unfold trim at m
    split at m <;> omega
  refine ⟨?_,?_,?_,?_,fun q=>(f.2.2.2 q).1⟩
  · have v := f.1
    rw [Center.word_bit _ _ r] at v
    exact v
  · intro a
    have v := (f.2.1 a).2
    rw [Center.word_bit _ _ (f.2.1 a).1] at v
    exact v
  · intro a
    have v := (f.2.2.1 a).2
    rw [Center.word_bit _ _ (f.2.2.1 a).1] at v
    exact v
  intro a
  have v := (f.2.2.2 a).2
  rw [Center.word_bit _ _ (f.2.2.2 a).1] at v
  exact v

end Rule30.MovingReel.ThreadPair
