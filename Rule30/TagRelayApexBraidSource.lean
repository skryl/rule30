import Rule30.ForwardLoomBobbin

/-! Bobbin with two independently present high sites in the first record.
A double high at the adjacent sites writes *both* daughters, Y and X.
At subsequent record boundaries the queue contains two full records.
The intermediate commands are kept, including all zero deletions. -/
namespace Rule30.TagRelay.Apex.Braid
open ForwardLoom.Bobbin (source O X Y)
open HiddenTile.Ivy.Fifo (Word table takeOne line tick)

abbrev Role := Fin 9
def entry (a b : Bool) : Role := if a then if b then 3 else 1 else if b then 2 else 0
def both : Word := [false,true,true,false,false]
def initial (s : Role) : Word := [O,X,Y,both,Y++X,X++X,X++Y,Y++Y,[]][s.val]!
def turn (s : Role) : Role := [8,2,1,4,5,6,7,4,8][s.val]!
def slot (n : Nat) : Fin 5 := ⟨n%5,by omega⟩
def contents (k : Fin 5) (s : Role) := line source (initial s) k.val
def advance (k : Fin 5) (s : Role) := if k=4 then turn s else s
def role (s : Role) : Nat → Role
  | 0 => s
  | n+1 => advance (slot n) (role s n)
def queue (s : Role) (n : Nat) := line source (initial s) n

theorem literal (a b : Bool) : initial (entry a b)=[false,a,b,false,false] := by
  cases a <;> cases b <;> rfl

theorem slot_step (n : Nat) : slot ((slot n).val+1)=slot (n+1) :=
  Fin.ext (show (n%5+1)%5=(n+1)%5 by omega)

theorem roll (k : Fin 5) (s : Role) :
    contents (slot (k.val+1)) (advance k s)=takeOne (table source k.val) (contents k s) := by
  decide +revert +kernel

theorem identity (s : Role) (n : Nat) : contents (slot n) (role s n)=queue s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := roll (slot n) (role s n)
    have c : table source (slot n).val=table source n :=
      congrArg source.rules (Fin.ext (show n%5%5=n%5 by omega))
    rw [slot_step,c,ih] at h
    rw [role,queue,tick]
    exact h

theorem after_five (s : Role) (m : Nat) : role s (5*(m+1))=turn (role s (5*m)) := by
  have v (k : Nat) : slot (5*m+k)=slot k := Fin.ext (show (5*m+k)%5=k%5 by omega)
  rw [Nat.mul_succ,role,role,role,role,role,v 4,v 3,v 2,v 1,show slot (5*m)=slot 0 from v 0]
  rfl

theorem start_cycle (m : Nat) : role 3 (5*(4*m+1))=4 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 4*(m+1)+1=4*m+1+1+1+1+1 by omega,after_five,after_five,after_five,after_five,ih]
    rfl

theorem two_daughters :
    queue 3 2=[true,false,false]++Y ∧
    queue 3 3=[false,false]++Y++X ∧ queue 3 5=Y++X := by decide +kernel

theorem rotated (m : Nat) :
    queue 3 (20*m+5)=Y++X ∧ queue 3 (20*m+10)=X++X ∧
    queue 3 (20*m+15)=X++Y ∧ queue 3 (20*m+20)=Y++Y := by
  have go (j : Nat) : queue 3 (5*j)=initial (role 3 (5*j)) := by
    rw [←identity,show slot (5*j)=0 from Fin.ext (show 5*j%5=0 by omega)]
    rfl
  rw [show 20*m+5=5*(4*m+1) by omega,show 20*m+10=5*(4*m+1+1) by omega,
    show 20*m+15=5*(4*m+1+1+1) by omega,show 20*m+20=5*(4*m+1+1+1+1) by omega,
    go,go,go,go,after_five 3 (4*m+1+1+1),after_five 3 (4*m+1+1),after_five 3 (4*m+1),start_cycle]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.TagRelay.Apex.Braid
