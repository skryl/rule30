import Rule30.ForwardLoomBobbin

/-! Adjacent physical inputs will be placed at separated Bobbin sites.
On 010a0000b the high at a, when present, writes a *single zero*.
At b the same rule can write a second zero. These zero appends change
the phase at which a generated high returns to the front. -/
namespace Rule30.TagRelay.Apex.Conjoin
open ForwardLoom.Bobbin (source X Y)
open HiddenTile.Ivy.Fifo (Word table takeOne line tick)

abbrev Role := Fin 9
def entry (a b : Bool) : Role := if a then if b then 4 else 2 else if b then 3 else 1
def pair (a b : Bool) : Word := [false,true,false,a,false,false,false,false,b]
def initial (s : Role) : Word :=
  [[],pair false false,pair true false,pair false true,pair true true,
    [false,true,false,false],X,X++[false],[false,false]][s.val]!
def turn (s : Role) : Role := [0,5,6,6,7,5,6,8,0][s.val]!
def slot (n : Nat) : Fin 10 := ⟨n%10,by omega⟩
def contents (k : Fin 10) (s : Role) := line source (initial s) k.val
def advance (k : Fin 10) (s : Role) := if k=9 then turn s else s
def role (s : Role) : Nat → Role
  | 0 => s
  | n+1 => advance (slot n) (role s n)
def queue (s : Role) (n : Nat) := line source (initial s) n

set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

theorem literal (a b : Bool) : initial (entry a b)=pair a b := by
  cases a <;> cases b <;> rfl

theorem slot_step (n : Nat) : slot ((slot n).val+1)=slot (n+1) :=
  Fin.ext (show (n%10+1)%10=(n+1)%10 by omega)

theorem roll (k : Fin 10) (s : Role) :
    contents (slot (k.val+1)) (advance k s)=takeOne (table source k.val) (contents k s) := by
  decide +revert +kernel

theorem identity (s : Role) (n : Nat) : contents (slot n) (role s n)=queue s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := roll (slot n) (role s n)
    have c : table source (slot n).val=table source n :=
      congrArg source.rules (Fin.ext (show n%10%5=n%5 by omega))
    rw [slot_step,c,ih] at h
    rw [role,queue,tick]
    exact h

theorem after_ten (s : Role) (m : Nat) : role s (10*(m+1))=turn (role s (10*m)) := by
  have v (k : Nat) : slot (10*m+k)=slot k := Fin.ext (show (10*m+k)%10=k%10 by omega)
  rw [Nat.mul_succ,role,role,role,role,role,role,role,role,role,role,
    v 9,v 8,v 7,v 6,v 5,v 4,v 3,v 2,v 1,show slot (10*m)=slot 0 from v 0]
  rfl

theorem translated (s : Role) (n : Nat) : role s (10+n)=role (turn s) n := by
  induction n with
  | zero => exact after_ten s 0
  | succ n ih =>
    rw [Nat.add_succ,role,role,ih,show slot (10+n)=slot n from Fin.ext (show (10+n)%10=n%10 by omega)]

theorem queue_later (s : Role) (n : Nat) : queue s (10+n)=queue (turn s) n := by
  rw [←identity,←identity,translated,
    show slot (10+n)=slot n from Fin.ext (show (10+n)%10=n%10 by omega)]

def stop (s : Role) : Option Nat := [some 0,none,none,none,some 22,none,none,some 12,some 2][s.val]!

theorem exhausted (s : Role) (n : Nat) : queue s n=[] ↔ ∃m,stop s=some m ∧ m≤n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h : n<10
    · have p : ∀u : Role,∀k : Fin 10, queue u k.val=[] ↔
          (stop u).any (·≤k.val) = true := by decide +kernel
      rw [p s ⟨n,h⟩]
      cases e : stop s <;> simp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [queue_later,ih k (by omega)]
    have v : ∀u : Role,stop (turn u)=(stop u).map (·-10) := by decide +kernel
    rw [v]
    cases stop s <;> simp <;> omega

theorem and_iff (a b : Bool) (n : Nat) :
    line source (pair a b) n=[] ↔ a=true ∧ b=true ∧ 22≤n := by
  rw [←literal,←show queue (entry a b) n=line source (initial (entry a b)) n from rfl,exhausted]
  have e : stop (entry a b)=(if a && b then some 22 else none) := by
    cases a <;> cases b <;> rfl
  rw [e]
  cases a <;> cases b <;> simp

/-- A generated high is read at different cursors after the two thin writes. -/
theorem later :
    queue 2 8=[false,false,false,true,false,false,false] ∧
    queue 4 8=[true,false,false,true,false,false,false] ∧
    queue 4 9=queue 2 9++[false] ∧ queue 2 10=X ∧ queue 4 10=X++[false] ∧
    queue 2 12=[false,false,false]++Y ∧ queue 4 12=[false,false,false,false]++Y ∧
    queue 2 17=[true,false,false] ∧ queue 4 17=[false,true,false,false] ∧
    queue 2 18=[false,false]++X ∧ queue 4 18=[true,false,false] := by
  decide +kernel

end Rule30.TagRelay.Apex.Conjoin
