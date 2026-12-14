import Rule30.WatchHeadRomTerminal

/-!
Only two counts are needed. Extending a nonempty suffix changes
its last digit by an amount independent of the old final bit.
Both possible corrections preserve the low two bits, including
that symbol's data bit.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)

def slot (j : Nat) (w : Word) := j+(w.length-1)
def count (w v : Word) := if w=[] then number v 1 else number v 2
def duration (j : Nat) (w v : Word) := scale (slot j w)*count w v

theorem last (b : Bool) (v : Word) :
    body (b::v)=body [b]+number v 2 := by
  have h := tall v
  by_cases z : v=[]
  · rw [z];rfl
  have a : 0<v.length := by cases v <;> simp_all
  rw [number,body,body,body,body]
  cases b <;> cases v.head? with
  | none => simp [digit];omega
  | some c => cases c <;> simp [digit] <;> omega

theorem suffix (u : Word) (b : Bool) (v : Word) (j : Nat) :
    launch j (u++b::v)=launch j (u++[b])+scale (j+u.length)*number v 2 := by
  induction u generalizing j with
  | nil =>
    rw [List.nil_append,List.nil_append,launch,launch,last,List.length_nil,Nat.add_zero,
      show body [b]+number v 2+1=body [b]+1+number v 2 by omega,Nat.mul_add]
    rfl
  | cons a u ih =>
    have x := (popRank j a (u++b::v)).2.2
    have y := (popRank j a (u++[b])).2.2
    have e : cost j a (u++b::v)=cost j a (u++[b]) := by cases u <;> rfl
    rw [e,ih] at x
    rw [List.cons_append,List.cons_append,List.length_cons,show j+(u.length+1)=j+1+u.length by omega]
    omega

theorem finalBit (w : Word) (h : w≠[]) : ∃ u b,w=u++[b] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases z : w=[]
    · exact ⟨[],a,by rw [z,List.nil_append]⟩
    obtain ⟨u,b,rfl⟩ := ih z
    exact ⟨a::u,b,rfl⟩

theorem appended (j : Nat) (w v : Word) :
    launch j w+duration j w v=launch j (w++v) := by
  by_cases h : w=[]
  · rw [h,duration,count,if_pos rfl,number,List.nil_append,launch,launch,
      show slot j []=j from rfl,←Nat.mul_add]
    have v0 := (bounds v).1
    congr 1
    rw [body];omega
  rw [duration,count,if_neg h]
  obtain ⟨u,b,rfl⟩ := finalBit w h
  rw [List.append_assoc,List.cons_append,List.nil_append,suffix u b v j,slot,List.length_append,
    show u.length+[b].length-1=u.length by simp]

theorem ample (v : Word) (e : v≠[]) : 32≤number v 2 := by
  have := tall v
  have a : 0<v.length := by cases v <;> simp_all
  rw [number,body];omega

theorem sizeBound (j : Nat) (w v : Word) : span v≤duration j w v := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (positive _))
  rw [count]
  split
  · exact (capacity v 1 (by decide) (by decide)).1
  exact (capacity v 2 (by decide) (by decide)).1

theorem timeBound (j : Nat) (w v : Word) (e : v≠[]) : slot j w<duration j w v := by
  have h : 5*slot j w<scale (slot j w) := Nat.lt_two_pow_self
  have z : 0<count w v := by
    rw [count]
    split
    · have := (capacity v 1 (by decide) (by decide)).1
      rw [span,if_neg e] at this;omega
    have := ample v e;omega
  exact Nat.lt_of_lt_of_le (by omega : slot j w<scale (slot j w)) (Nat.le_mul_of_pos_right _ z)

end Rule30.HeadRom
