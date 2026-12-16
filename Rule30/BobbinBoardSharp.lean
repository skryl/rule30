import Rule30.BobbinBoardGenerated

/-! Sharp examples. The generated pair differs at the very first
source cell. Its negative branch enters a genuine ten-command cycle. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.BoardTail.Sharp
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option Elab.async false

def switch (b : Bool) : Word :=
  [b,false,false,true,false,false,false,false,true,true,false,false,false,true,
   false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,
   false,false,false,false,true,false,false,false,false,true,
   false,false,false,false,true,false,false,false,false,true]++List.replicate 24 false

def contact (b : Bool) : Word :=
  [b,true,false,false,false,false,true,false,false,false,false,true,false,false,false,
   false,b,false,false,false,!b,false,false,false,false]

def literal : Word := List.replicate 18 false++true::copies W 6

theorem sizes (b : Bool) : (switch b).length=73 ∧ (contact b).length=25 := ⟨rfl,rfl⟩

theorem different : (switch true).tail=(switch false).tail := rfl

theorem atTest (b : Bool) : line source (switch b) 82=contact b := by
  cases b <;> rfl

theorem after (b : Bool) :
    line source (switch b) 83=(contact b).tail++(if b then X else []) := by
  rw [show 83=82+1 from rfl,tick,atTest]
  cases b <;> simp [takeOne,contact]
  rfl

theorem five : (read (switch true) 83).ones=[3,3,3,3,3] := by
  rw [read,after]
  rfl

theorem six : (read literal 19).ones=[3,3,3,3,3,3] := rfl

theorem unique {x : Word} {t : Nat} (v : line source x t≠[]) (z : line source x (t+1)=[])
    (i : Nat) : line source x i=[] ↔ t+1≤i := by
  constructor
  · intro h
    by_cases l : i≤t
    · have a := Bobbin.blank _ _ (t-i) h
      rw [Nat.add_sub_of_le l] at a
      exact (v a).elim
    omega
  intro l
  have a := Bobbin.blank _ _ (i-(t+1)) z
  rwa [Nat.add_sub_of_le l] at a

theorem positive (i : Nat) : line source (switch true) i=[] ↔ 117≤i :=
  unique (t:=116) (by decide) rfl i

theorem initial (i : Nat) : line source literal i=[] ↔ 56≤i :=
  unique (t:=55) (by decide) rfl i

theorem sync {x : Word} {s t : Nat} (a : phase s=phase t)
    (e : line source x s=line source x t) (n : Nat) :
    line source x (s+n)=line source x (t+n) ∧ phase (s+n)=phase (t+n) := by
  induction n with
  | zero => exact ⟨e,a⟩
  | succ n ih =>
    rw [Nat.add_succ,Nat.add_succ,tick,tick,ih.1,
      show table source (s+n)=birth (phase (s+n)) from rfl,
      show table source (t+n)=birth (phase (t+n)) from rfl,phase.add,phase.add,ih.2]
    exact ⟨rfl,rfl⟩

theorem orbit (n : Nat) :
    line source (switch false) (108+10*n)=[false,false,false,true,false,false,false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : line source (switch false) 108=line source (switch false) 118 := rfl
    rw [Nat.mul_succ,show 108+(10*n+10)=118+10*n by omega,←(sync (s:=108) (t:=118) rfl e (10*n)).1]
    exact ih

theorem negative (n : Nat) : line source (switch false) n≠[] := by
  intro h
  have a := Bobbin.blank _ _ (108+10*n-n) h
  rw [Nat.add_sub_of_le (by omega),orbit] at a
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.BoardTail.Sharp
