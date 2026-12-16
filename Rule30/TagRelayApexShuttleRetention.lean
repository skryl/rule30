import Rule30.TagRelayApexShuttleInput

/-! The first Y seen from the right writes a literal residue bit at
site five. Every intervening X preserves that bit until the other Y
arrives. The gap is unrestricted. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def headPart (r j : Nat) := zeros r ++ true::zeros j
def mark (r m : Nat) := r+1+m

theorem part_length (r j : Nat) : (headPart r j).length=mark r j := by
  simp [headPart,zeros,mark]
  omega

theorem divide (l m r : Nat) : records r m l=headPart r m ++ true::zeros l := by
  simp [records,headPart,List.append_assoc]

theorem zeros_append (i j : Nat) : zeros (i+j)=zeros i ++ zeros j := by
  unfold zeros
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem split (l m r j : Nat) (h : j≤m) :
    records r m l=headPart r j ++ (zeros (m-j) ++ true::zeros l) := by
  have a : zeros m=zeros j ++ zeros (m-j) := by
    rw [←zeros_append,Nat.add_sub_of_le h]
  rw [records,a]
  simp [headPart,List.append_assoc]

theorem held (l m r j : Nat) (h : j≤m) :
    label (records r m l) (mark r j)=stored (second r==2) := by
  rw [←part_length,read_prefix _ _ _ (split l m r j h),headPart,read_append,read_zero,
    fixed _ rfl,zeros_length,Nat.zero_add,read,read_zero]
  have z (w : Nat) : move w r true waiting=stored (second r==2) := by
    rw [move,if_pos rfl,marker,if_pos rfl]
  rw [z,fixed _ ((by decide +kernel : ∀b : Bool,rotate (stored b)=stored b) _)]

theorem marker_at (l m r : Nat) : (records r m l)[mark r m]?=some true := by
  rw [divide,←part_length,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem after (m r : Nat) {l j : Nat} (h : j<l) :
    (records r m l)[mark r m+1+j]?=some false := by
  rw [divide,←part_length,List.getElem?_append_right (by omega),
    show (headPart r m).length+1+j-(headPart r m).length=j+1 by omega,List.getElem?_cons_succ]
  simp [zeros,h]

theorem tail_length (l m r : Nat) : (records r m l).length=mark r m+1+l := by
  rw [length,mark]
  omega

variable {x : Row} {l m r : Nat}

theorem retained (g : Prepared (jobs (records r m l)) x waiting) (j : Nat) (h : j≤m) :
    run x (541959*mark r j) 5=(second r==2) := by
  have z := resume g Serial.quiet (mark r j)
  rw [Serial.raw] at z
  have e : state (jobs (records r m l)) waiting Serial.quiet (mark r j)=stored (second r==2) :=
    held _ _ _ _ h
  rw [e] at z
  have p := (z.word 5 ((by decide +kernel : ∀b : Bool,5<span (stored b)) _)).symm
  exact p.trans ((by decide +kernel : ∀b : Bool,(HiddenTile.Holly.Home.Sixteen.code (stored b)).testBit 5=b) _)

theorem charged (g : Prepared (jobs (records r m l)) x waiting) :
    run x (Retry.tick (mark r m)) 42512=true := by
  rw [Retry.tick,signal g,←label,held _ _ _ _ (Nat.le_refl _)]
  exact (by decide +kernel : ∀b : Bool,sense (stored b)=true) _

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
