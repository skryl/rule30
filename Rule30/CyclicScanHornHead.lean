import Rule30.CyclicScanHornSites

/-! The source word at the head on every visit, including live four-zero groups which differ from true emptiness. -/
namespace Rule30.CyclicScan.Horn
open CTS
open Symbol
set_option Elab.async false

def head (v : List Symbol) := v.head?.getD zero

def lead (p q : Nat) (a b : Bool) (j : Nat) : Symbol :=
  if j=0 then B b else if j=1 then A a else if j<2+p then hold
  else if j<second p q then D b else if j=second p q then H a else zero

variable {p q j : Nat} {b : Bool}

theorem held (l : 2≤j) (h : j<2+p) (q : Nat) (a b : Bool) :
    head (line p q a b j)=hold := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [consumed (show i≤p by omega),show p-i=p-i-1+1 by omega,List.replicate_succ]
  rfl

theorem selectedHead (l : 2+p≤j) (h : j<second p q) (a b : Bool) :
    head (line p q a b j)=D b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold second first at h
  rw [residual p (show i≤q+1 by omega),show q+1-i=q+1-i-1+1 by omega,List.replicate_succ]
  rfl

theorem zeroHead (l : second p q<j) (h : j<boundary p q b) (a : Bool) :
    head (line p q a b j)=zero := by
  rw [date] at h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show second p q+1≤j by omega)
  rw [line,add,←line,waiting,erase _ (by omega),
    show count p q b-i=count p q b-i-1+1 by omega,List.replicate_succ]
  rfl

theorem upstream (h : j<early p q) (a b : Bool) :
    head (line p q a b j)=lead p q a b j := by
  rw [lead]
  split
  · subst j;rfl
  split
  · subst j;rw [one];rfl
  split
  · exact held (by omega) (by assumption) _ _ _
  split
  · exact selectedHead (by omega) (by assumption) _ _
  split
  · subst j;rw [(fifo _ _ _ _).2];rfl
  exact zeroHead (by omega) (by have := order p q b;omega) _

theorem downstream (h : boundary p q b≤j) (a : Bool) :
    head (line p q a b j)=
      if a then (if odd (j-boundary p q b) then left else right) else zero := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [after,Nat.add_sub_cancel_left]
  cases a
  · rfl
  rw [spin,if_pos rfl,odd]
  split <;> split <;> first | rfl | (simp_all <;> omega)

end Rule30.CyclicScan.Horn
