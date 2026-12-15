import Rule30.WatchHeadCanalDuplexPhase

/-! Two disjoint literal windows of the original tape. No comparison
or search for a delimiter enters the definition of either window. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge

def span (n : Nat) := 14*n+7
def skip (c : Bool) (n : Nat) := 14*(n+1+c.toNat)
def strip (p : Nat) (w : Bits) := w.drop (14*p)
def west (xs : Bits) (n : Nat) (w : Bits) := (strip xs.length w).take (span n)
def east (xs : Bits) (n : Nat) (w : Bits) := ((strip xs.length w).drop (skip (mode xs) n)).take (span n)
def batch (n : Nat) := inputs (Depth.group n)
def beginBits (n : Nat) := batch n++[false]
def padded (n : Nat) (c : Bool) := beginBits n++[c,false,false,false,false,false]

variable (n : Nat) (xs : Bits) (b : Bool)

theorem disjoint : span n<skip (mode xs) n ∧ skip (mode xs) n+span n≤Ratio.size n := by
  unfold span skip Ratio.size
  cases mode xs <;> simp <;> omega

theorem peel : strip xs.length (raw xs n b)=Ratio.raw n b := by
  rw [strip,raw,←Tide.width,List.drop_left]

theorem plus (m : Nat) : batch (m+n)=batch m++batch n := by
  rw [batch,batch,batch,Depth.add,inputs,List.flatMap_append];rfl

theorem long : (batch n).length=14*n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [plus,List.length_append,h,show (batch 1).length=14 from rfl];omega

theorem before : (beginBits n).length=14*n+1 := by
  rw [beginBits,List.length_append,long];rfl

theorem full : (padded n b).length=span n := by
  rw [padded,List.length_append,before];rfl

theorem first (m k : Nat) : Depth.raw m k false=
    batch m++(frame (some false)++(batch k++frame none)) := by
  simp [Depth.raw,Depth.line,Depth.arm,inputs,Duel.tag,batch,List.flatMap_append]

theorem crop (i m k : Nat) (h : i+n≤m) :
    ((Depth.raw m k false).drop (14*i)).take (span n)=padded n (decide (i+n=m)) := by
  let r := m-(i+n)
  have e : batch m=batch i++(batch n++batch r) := by
    rw [←plus,←plus,show i+(n+r)=m by unfold r;omega]
  rw [first,e,List.append_assoc,List.append_assoc,←long i,List.drop_left,
    span,←long n,List.take_append]
  by_cases g : i+n=m
  · rw [show r=0 by unfold r;omega,show batch 0=[] from rfl,List.nil_append,
      decide_eq_true g,padded,beginBits,List.append_assoc]
    rfl
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by unfold r;omega)
  rw [ha,show batch (a+1)=frame (some true)++batch a from rfl,List.append_assoc,
    decide_eq_false g,padded,beginBits,List.append_assoc]
  rfl

theorem low : west xs n (raw xs n b)=padded n false := by
  rw [west,peel]
  have v (m k : Nat) (h : n<m) : (Depth.raw m k false).take (span n)=padded n false := by
    have g := crop n 0 m k (by omega)
    simpa only [Nat.mul_zero,List.drop_zero,decide_eq_false (show ¬0+n=m by omega)] using g
  cases b
  · exact v (2*(n+1)) (2*(n+1)) (by omega)
  exact v (3*(n+1)) (n+1) (by omega)

theorem other : east xs n (raw xs n b)=padded n (mode xs && !b) := by
  rw [east,peel,skip]
  cases b
  · rw [show Ratio.raw n false=Depth.raw (2*(n+1)) (2*(n+1)) false from rfl,
      crop _ _ _ _ (by cases mode xs <;> simp <;> omega)]
    congr 1; cases mode xs <;> simp <;> omega
  rw [show Ratio.raw n true=Depth.raw (3*(n+1)) (n+1) false from rfl,
    crop _ _ _ _ (by cases mode xs <;> simp <;> omega)]
  congr 1; cases mode xs <;> simp <;> omega

end Rule30.SparseTag.Tide.Duplex.Challenge
