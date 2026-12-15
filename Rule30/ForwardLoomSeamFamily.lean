import Rule30.ForwardLoomSeamPair

/-! Arbitrarily many real nonmarked 0001 writes before the first
mark. At a fixed length the position of the first alarm can vary.
The two negative comparisons use the same absolute geometry. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def lead (k : Nat) := false::List.replicate k true
def trials (k l : Nat) (a b : Bool) := lead k++a::b::List.replicate l true
def positive (k l : Nat) := trials k l false true
def full (k l : Nat) := trials k l true true
def skipped (k l : Nat) := trials k l false false
def early (k : Nat) := 20*k+25
def actual (k : Nat) := 20*k+45
def whenSent (k : Nat) := 20*k+60
def commandNumber (k l : Nat) := 8*k+4*l+21

theorem extending (k : Nat) : lead (k+1)=lead k++[true] := by
  simp [lead,List.replicate_succ']

theorem entered (k : Nat) : Prefix (lead k) true k := by
  induction k with
  | zero => exact Prefix.snoc (b:=false) .empty rfl
  | succ k ih =>
    rw [extending]
    exact Prefix.snoc (b:=true) ih rfl

theorem rank_low (k : Nat) : Prefix (lead k++[false]) false k :=
  Prefix.snoc (b:=false) (entered k) rfl

theorem dimensions (k l : Nat) (a b : Bool) :
    (trials k l a b).length=k+l+3 ∧ code.start (trials k l a b)=1-310*↑(k+l+4 : Nat) := by
  have e : (trials k l a b).length=k+l+3 := by
    simp [trials,lead]
    omega
  exact ⟨e,by rw [boundary,e]⟩

private theorem repeat_first (k : Nat) (v : Word) (r : Option Nat)
    (h : first true v=r) :
    first false (lead k++v)=(r.map (fun i => i+k+1)) := by
  induction k generalizing v r with
  | zero =>
    rw [lead,List.cons_append,List.replicate_zero,List.nil_append,first]
    cases r <;> simp [hit,turn,h]
  | succ k ih =>
    rw [extending,List.append_assoc,List.singleton_append]
    have a : first true (true::v)=r.map Nat.succ := by
      rw [first];simp [hit,turn,h]
    rw [ih _ _ a]
    cases r <;> simp <;> omega

theorem active (k l : Nat) : first false (positive k l)=some (k+2) := by
  rw [positive,trials,repeat_first k _ (some 1) (by rw [first];rfl)]
  simp
  omega

theorem miss (k l : Nat) (b : Bool) : first false (trials k l b b)=none := by
  have g (m : Nat) : first true (List.replicate m true)=none := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,first];simp [hit,turn,ih]
  rw [trials,repeat_first k _ none]
  · rfl
  cases b <;> simp [first,hit,turn,g]

theorem sends (k l : Nat) :
    First (start (positive k l)) (commandNumber k l) ∧
      Sent (seed (positive k l)) (whenSent k) := by
  have t := (rank_low k).reserved (v:=true::List.replicate l true) rfl rfl
  dsimp only at t
  rw [←(rank_low k).position,List.append_assoc,List.singleton_append] at t
  have e : (lead k++[false]).length=k+2 := by simp [lead]
  have a : age (positive k l) (lead k++[false]) k+1=commandNumber k l := by
    rw [age,steps,e,positive,(dimensions _ _ _ _).1,commandNumber]
    omega
  have b : date (lead k++[false]).length=whenSent k := by
    rw [date,shift,e,whenSent]
    omega
  rw [←a,←b]
  exact ⟨t.1,t.2.1⟩

theorem earlier_write {j k : Nat} (l : Nat) (e : j<k) :
    let w := positive k l
    let d := steps w+(2*((j+1)+j)+1)
    returned (run (seed w) (20*j+40))=loop ∧ issued (after (start w) d)=loop := by
  let v := true::(List.replicate (k-j-1) true++false::true::List.replicate l true)
  have w : positive k l=lead j++v := by
    rw [positive,trials,lead,lead,List.cons_append,List.cons_append]
    have t : List.replicate k true=List.replicate j true++true::List.replicate (k-j-1) true := by
      have add (a b : Nat) : List.replicate (a+b) true=List.replicate a true++List.replicate b true := by
        induction a with
        | zero => simp
        | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
      rw [←List.replicate_succ,←add,show j+(k-j-1+1)=k by omega]
    rw [t,List.append_assoc,List.cons_append]
  have u := (entered j).ordinary (v:=v) rfl rfl
  dsimp only at u ⊢
  rw [←(entered j).position] at u
  have m : date (lead j).length=20*j+40 := by simp [date,shift,lead];omega
  have n : (lead j).length=j+1 := by simp [lead]
  rw [w,←m,←n,←Nat.add_assoc]
  exact ⟨u.1,u.2.1.symm.trans u.1⟩

end Rule30.ForwardLoom.Seam
