import Rule30.CyclicBankTrial

/-! Single-site control of two widely separated input letters.
The equal-length fixtures are a halting word and two nonhalting
words, each obtained from the first by one raw input flip. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

theorem replace (u v : List Record) (x y : Bool) :
    let i := (↑(u.length+1) : Int)
    flip (tape (u++⟨x,y⟩::v)) i=tape (u++⟨!x,y⟩::v) := by
  dsimp only
  funext j
  by_cases b : j≤0
  · rw [flip,if_neg (by omega),tape.first _ _ b,tape.first _ _ b]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, j=↑(n+1) := ⟨j.toNat-1,by omega⟩
  rw [flip,tape.record,tape.record]
  by_cases l : n<u.length
  · rw [if_neg (by omega),List.getElem?_append_left l,List.getElem?_append_left l]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  by_cases a : n=u.length
  · subst n;rw [if_pos rfl,Nat.sub_self];rfl
  rw [if_neg (by omega),show n-u.length=(n-u.length-1)+1 by omega]
  rfl

theorem toggle (u v : List Record) (x y : Bool) :
    edit (seed (u++⟨x,y⟩::v)) (pin ↑(u.length+1))=seed (u++⟨!x,y⟩::v) := by
  have q := splice (tape (u++⟨x,y⟩::v)) ↑(u.length+1) 0 0 (Or.inl rfl)
  simpa only [seed,replace,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,run] using q

namespace Fixture

def zeros (m : Nat) := List.replicate m ((false,false) : Pair)
def gap (m : Nat) := (zeros m).flatMap layout
def data (m : Nat) (a b : Bool) := ((a,false)::(zeros m ++ [(b,false)])).flatMap bits

theorem gap_size (m : Nat) : (gap m).length=2*m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    change ((List.replicate (n+1) _).flatMap layout).length=_
    rw [List.replicate_succ,List.flatMap_cons,List.length_append]
    change 2+(gap n).length=_
    omega

theorem gap_empty (m : Nat) : (gap m).flatMap again=[] := by
  induction m with
  | zero => rfl
  | succ n ih =>
    unfold gap zeros
    rw [List.replicate_succ,List.flatMap_cons,List.flatMap_append]
    exact ih

theorem even (m : Nat) (a b : Bool) : (data m a b).length%2=0 := by
  have l (v : List Pair) : (v.flatMap bits).length=2*v.length := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
      change 2+_=_
      omega
  rw [data,l];omega

theorem records (m : Nat) (a b : Bool) :
    compile (data m a b)=⟨a,true⟩::blank::(gap m ++ [⟨b,true⟩,blank]) := by
  have r (v : List Pair) : split (v.flatMap bits)=v := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      change split (p.1::p.2::v.flatMap bits)=_
      rw [split,ih]
  rw [compile,data,r,List.flatMap_cons,List.flatMap_append]
  rfl

theorem test (m : Nat) (a b : Bool) :
    Stops (beginTape (data m a b)) ↔ a=false ∧ b=false := by
  rw [arbitrary.stops _ (even m a b),records,List.flatMap_cons,List.flatMap_cons,
    List.flatMap_append,gap_empty]
  cases a <;> cases b <;> decide

theorem first (m : Nat) :
    edit (seed (compile (data m false false))) (pin 1)=seed (compile (data m true false)) := by
  rw [records,records]
  exact toggle [] (blank::(gap m ++ [⟨false,true⟩,blank])) false true

theorem last (m : Nat) :
    edit (seed (compile (data m false false))) (pin ↑(2*m+3))=seed (compile (data m false true)) := by
  rw [records,records]
  have h := toggle (⟨false,true⟩::blank::gap m) [blank] false true
  rw [List.length_cons,List.length_cons,gap_size] at h
  exact h

end Fixture

end Rule30.CyclicBank
