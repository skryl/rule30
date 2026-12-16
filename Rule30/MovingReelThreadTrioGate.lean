import Rule30.MovingReelThreadTrio

/-!
Full checks the 53-cell recurrence, mark checks one inverted
output, light preserves the 46-cell core after that change.
All three certify the next early input.
-/
namespace Rule30.MovingReel.ThreadTrio
open March (joined cropped dedup)
open March.Fifo (trim)
open Center.Reverse (word)
open Center (driven)

inductive Mode where
  | full | mark | light
  deriving DecidableEq

def start (d : Mode) : Nat := if d=.light then 46 else 53
def stop (d : Mode) : Nat := if d=.full then 53 else 46
def flip (d : Mode) := decide (d=.mark)

def cuts (b : Slot) (d : Mode) : Nat :=
  match b,d with
  | (false,false,false),.full => 0x430c0c58ff
  | (false,false,false),.mark => 0x2fc91787ff
  | (false,false,false),.light => 0x2fc9178087
  | (true,false,false),.full => 0x2070c207ff
  | (true,false,false),.mark => 0x532407ffff
  | (true,false,false),.light => 0x5324e002ff
  | (false,true,false),.full => 0x1f048062ff
  | (false,true,false),.mark => 0x2aa381ffff
  | (false,true,false),.light => 0x2aa38003ff
  | (true,true,false),.full => 0x380cc418ff
  | (true,true,false),.mark => 0x1fd57807ff
  | (true,true,false),.light => 0x1fd5780560
  | (false,false,true),.full => 0x798031a787
  | (false,false,true),.mark => 0x1c0729ffff
  | (false,false,true),.light => 0x1c0729ce0f
  | (true,false,true),.full => 0x429a5e67c0
  | (true,false,true),.mark => 0x29ea9d0fff
  | (true,false,true),.light => 0x29ea9d001f
  | (false,true,true),.full => 0x712f9920f
  | (false,true,true),.mark => 0x7000cfffff
  | (false,true,true),.light => 0x7030001fff
  | (true,true,true),.full => 0x424c9d00ff
  | (true,true,true),.mark => 0x1f654c67ff
  | (true,true,true),.light => 0x1f654c61b0

def edit (d : Mode) (t x : Nat) := if t=4 ∧ flip d=true then x ^^^ 2^65 else x
def choices (b : Slot) (d : Mode) (t w x : Nat) :=
  let y := edit d t x
  [driven y (west.testBit t)%2^(trim (cuts b d) t w),
   driven (y+2^w) (west.testBit t)%2^(trim (cuts b d) t w)]

def allowed (b : Slot) (d : Mode) (t w x : Nat) :=
  decide ((west.testBit t=true ∨ x.testBit 0=east.testBit t) ∧
    (t=35 → 47<w ∧ x.testBit 47=b.1) ∧
    (t=3 → d≠.light → 66<w ∧ x.testBit 66=(!b.2.2)) ∧
    (t=4 → d≠.light → 65<w ∧ x.testBit 65=b.2.2))

def verify (b : Slot) (d : Mode) (t w : Nat) : Nat → List Nat → Bool
  | 0,s => decide (stop d≤w) && s.all (fun x=>x%2^stop d == token (rotate b) (stop d))
  | k+1,s => s.all (allowed b d t w) && verify b d (t+1) (trim (cuts b d) t w)
      k (s.flatMap (choices b d t w)).eraseDups

def Inside (b : Slot) (d : Mode) (z : Row) (t : Nat) :=
  ∃w s,word z (-19) w∈s ∧ verify b d t w (39-t) s=true

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem checked (b : Slot) (d : Mode) :
    verify b d 0 (18+start d) 39 [head+2^18*token b (start d)]=true := by
  rcases b with ⟨x,y,z⟩
  cases d <;> cases x <;> cases y <;> cases z <;> decide +kernel

variable {z : Row} {b : Slot} {d : Mode} {t w : Nat}

theorem toggleWord (z : Row) (l : 65<w) :
    word (toggle z) (-19) w=(word z (-19) w ^^^ 2^65) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i<w
  · rw [Center.word_bit _ _ h,Center.word_bit _ _ h,toggle]
    by_cases e : i=65
    · subst i;simp
    rw [if_neg (by omega),decide_eq_false (by omega)]
    simp
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short (toggle z) (-19) w),
    ←Nat.mod_eq_of_lt (Center.Reverse.short z (-19) w),Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow,decide_eq_false h,decide_eq_false (by omega : ¬65=i)]
  simp

theorem update (z : Row) (l : t=4 → flip d=true → 65<w) :
    word (act (flip d) t z) (-19) w=edit d t (word z (-19) w) := by
  rw [act,edit]
  split
  · rename_i e
    exact toggleWord z (l e.1 e.2)
  rfl

theorem state {n w : Nat} {s : List Nat}
    (g : word z (-19) w∈s) (e : verify b d t w (n+1) s=true) :
    (west.testBit t=true ∨ z (-19)=east.testBit t) ∧
    (t=35 → z 28=b.1) ∧ (t=3 → d≠.light → z 47=(!b.2.2)) ∧
    (t=4 → d≠.light → z 46=b.2.2) ∧ (t=4 → flip d=true → 65<w) := by
  rw [verify,Bool.and_eq_true] at e
  have h := List.all_eq_true.mp e.1 _ g
  unfold allowed at h
  have f := of_decide_eq_true h
  have r : 0<w := by
    have aux {k v i : Nat} {a : List Nat} (x : verify b d i v k a=true) : 0<v := by
      induction k generalizing i v a with
      | zero =>
        rw [verify,Bool.and_eq_true] at x
        exact Nat.lt_of_lt_of_le (show 0<stop d by cases d <;> decide) (of_decide_eq_true x.1)
      | succ k ih =>
        rw [verify,Bool.and_eq_true] at x
        have m := ih x.2
        unfold trim at m
        split at m <;> omega
    have m := aux e.2
    unfold trim at m
    split at m <;> omega
  refine ⟨?_,?_,?_,?_,fun q a=>(f.2.2.2 q (by cases d <;> simp [flip] at *)).1⟩
  · have v := f.1
    rw [Center.word_bit _ _ r] at v
    exact v
  · intro a
    have v := (f.2.1 a).2
    rw [Center.word_bit _ _ (f.2.1 a).1] at v
    exact v
  · intro a u
    have v := (f.2.2.1 a u).2
    rw [Center.word_bit _ _ (f.2.2.1 a u).1] at v
    exact v
  intro a u
  have v := (f.2.2.2 a u).2
  rw [Center.word_bit _ _ (f.2.2.2 a u).1] at v
  exact v

end Rule30.MovingReel.ThreadTrio
