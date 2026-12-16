import Rule30.CyclicScanHornBack

/-! After H(a) is read, the queue holds a data-dependent number of four-zero blocks followed by one surviving cyclic symbol or nothing. This gives exact emptiness at every source step. -/
namespace Rule30.CyclicScan.Horn
open CTS
open Symbol
set_option Elab.async false

def spin : Bool → Nat → List Symbol
  | false,_ => []
  | true,k => if k%2=0 then [right] else [left]

def count (p q : Nat) (b : Bool) := if b then p+(q+1) else p
def boundary (p q : Nat) (b : Bool) := if b then late p q else early p q

theorem blanksGone (n : Nat) (u : List Symbol) :
    go (List.replicate n zero ++ u) n=u := by
  have h := moveD false n u
  simpa [D,blanks] using h

theorem erase (u : List Symbol) {i n : Nat} (l : i≤n) :
    go (List.replicate n zero ++ u) i=List.replicate (n-i) zero ++ u := by
  rw [show List.replicate n zero=List.replicate i zero ++ List.replicate (n-i) zero by
    rw [←combine,Nat.add_sub_of_le l],List.append_assoc,blanksGone]

theorem spinNext (a : Bool) (k : Nat) : pop (spin a k)=spin a (k+1) := by
  cases a with
  | false => rfl
  | true =>
    rw [spin,spin]
    split <;> split <;> first | rfl | omega

theorem cycling (a : Bool) (k : Nat) : go (keep a) k=spin a k := by
  induction k with
  | zero => cases a <;> rfl
  | succ k ih => rw [go,ih,spinNext]

theorem waiting (p q : Nat) (a b : Bool) :
    line p q a b (second p q+1)=List.replicate (count p q b) zero ++ keep a := by
  rw [released]
  cases b <;> simp [count,blanks,combine,List.append_assoc]

theorem date (p q : Nat) (b : Bool) :
    boundary p q b=second p q+1+count p q b := by
  cases b <;> simp [boundary,late,early,count,Nat.add_assoc]

theorem after (p q : Nat) (a b : Bool) (k : Nat) :
    line p q a b (boundary p q b+k)=spin a k := by
  rw [date,line,add,add,←line,waiting,blanksGone,cycling]

theorem before (p q : Nat) (a b : Bool) {j : Nat} (h : j<boundary p q b) :
    line p q a b j≠[] := by
  rw [date] at h
  by_cases l : j≤second p q
  · intro g
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le l
    have k := (fifo p q a b).2
    have d : go [] r=[] := by clear e; induction r with
      | zero => rfl
      | succ r ih => rw [go,ih];rfl
    rw [e,line,add,←line,g,d] at k
    contradiction
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show second p q+1≤j by omega)
  rw [e,line,add,←line,waiting,erase _ (by omega),
    show count p q b-i=count p q b-i-1+1 by omega,List.replicate_succ,List.cons_append]
  simp

theorem ended (p q : Nat) (a b : Bool) (j : Nat) :
    line p q a b j=[] ↔ a=false ∧ boundary p q b≤j := by
  by_cases l : boundary p q b≤j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [after]
    cases a <;> simp [spin]
    split <;> simp
  exact iff_of_false (before p q a b (by omega)) (fun g => l g.2)

theorem empty (p q : Nat) (a b : Bool) (k : Nat) :
    halted (source (input p q a b) k) ↔ a=false ∧ 4*boundary p q b≤k := by
  rw [halt,←line,ended]
  apply and_congr_right
  intro _
  omega

end Rule30.CyclicScan.Horn
