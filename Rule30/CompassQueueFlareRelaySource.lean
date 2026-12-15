import Rule30.CompassQueueFastRaw

/-! A cyclic table with a nonempty unmarked orbit. One three-command
block rewrites 101 to 101. Opposite end bits route the first symbol
appended by the source either to the mark or around the cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open Pulse (Word)
open CTS (Program Config initial next halted)

def program : Program where
  size := 3
  positive := by decide
  rules i := if i.val=2 then [false,true] else [true]

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;change (if i.val=2 then [false,true] else [true]).length≤2;split <;> decide

def block (b : Bool) : Word := [b,false,true]
def copies : Nat → Word
  | 0 => []
  | m+1 => block true ++ copies m

def tape (m : Nat) (b : Bool) := block b ++ copies m ++ [!b]
def depth (m : Nat) := 3*(m+1)
def start (w : Word) := initial program w
def after (m : Nat) (b : Bool) := if b then false::copies (m+1) else copies (m+1)
def atStep (w : Word) (u : Nat) := iterateSource next (start w) u

theorem count (m : Nat) : (copies m).length=3*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,List.length_append,ih];change 3+_=3*(m+1);omega

theorem length (m : Nat) (b : Bool) : (tape m b).length=depth m+1 := by
  rw [tape,List.length_append,List.length_append,count]
  change 3+3*m+1=3*(m+1)+1
  omega

theorem plus (s : Config program) (u v : Nat) :
    iterateSource next s (u+v)=iterateSource next (iterateSource next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem oneMore (s : Config program) (u : Nat) :
    iterateSource next s (u+1)=next (iterateSource next s u) := plus s u 1

def Active (s : Config program) := ¬halted s ∧ ¬target.marked s

theorem round (b : Bool) (w : Word) :
    atStep (block b++w) 3=start (w++(if b then block true else [false,true])) ∧
    ∀ u<3, Active (atStep (block b++w) u) := by
  constructor
  · cases b with
    | false => simp [atStep,start,initial,iterateSource,next,program,block]
    | true => simp [atStep,start,initial,iterateSource,next,program,block,List.append_assoc]
  intro u h
  rcases show u=0 ∨ u=1 ∨ u=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  · cases b <;> exact ⟨(by intro e;cases e),fun z => (by have g : some false=some true := z.2;contradiction)⟩
  cases b <;> exact ⟨(by intro e;cases e),fun z => (by have g : (2:Nat)=1 := congrArg Fin.val z.1;omega)⟩

theorem back (m : Nat) : copies m++block true=copies (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,List.append_assoc,ih];rfl

theorem rotate (m : Nat) (w : Word) :
    atStep (copies m++w) (3*m)=start (w++copies m) ∧
    ∀ u<3*m, Active (atStep (copies m++w) u) := by
  induction m generalizing w with
  | zero => simp [copies,atStep,iterateSource]
  | succ m ih =>
    rw [copies,List.append_assoc]
    have a := round true (copies m++w)
    have g (u : Nat) : atStep (block true++(copies m++w)) (3+u)=
        atStep (copies m++(w++block true)) u := by
      rw [atStep,plus,show iterateSource next _ 3=_ from a.1,List.append_assoc];rfl
    constructor
    · rw [show 3*(m+1)=3+3*m by omega,g,(ih _).1,List.append_assoc]
    intro u h
    by_cases l : u<3
    · exact a.2 u l
    rw [show u=3+(u-3) by omega,g]
    exact (ih _).2 _ (by omega)

theorem arrival (m : Nat) (b : Bool) :
    atStep (tape m b) (depth m)=start (after m b) ∧
    ∀ u<depth m, Active (atStep (tape m b) u) := by
  rw [tape,List.append_assoc]
  let v := if b then block true else [false,true]
  have a := round b (copies m++[!b])
  have g (u : Nat) : atStep (block b++(copies m++[!b])) (3+u)=
      atStep (copies m++([!b]++v)) u := by
    rw [atStep,plus,show iterateSource next _ 3=_ from a.1,List.append_assoc];rfl
  constructor
  · rw [show depth m=3+3*m by unfold depth;omega,g,(rotate ..).1]
    cases b <;> rfl
  intro u h
  by_cases l : u<3
  · exact a.2 u l
  rw [show u=3+(u-3) by omega,g]
  exact (rotate ..).2 _ (by unfold depth at h;omega)

theorem generated (m : Nat) :
    (∀ u≤depth m, Active (atStep (tape m true) u)) ∧
    target.marked (atStep (tape m true) (depth m+1)) ∧
    (atStep (tape m true) (depth m+1)).tape=copies (m+1) := by
  constructor
  · intro u h
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · exact (arrival ..).2 _ l
    rw [(arrival ..).1]
    exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  rw [atStep,oneMore,show iterateSource next _ _=_ from (arrival m true).1]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem repeating (m u : Nat) :
    atStep (copies (m+1)) (3+u)=atStep (copies (m+1)) u := by
  have g := (round true (copies m)).1
  rw [if_pos rfl] at g
  rw [back] at g
  change atStep (copies (m+1)) 3=_ at g
  rw [atStep,plus,show iterateSource next _ 3=_ from g];rfl

theorem live (m u : Nat) : Active (atStep (copies (m+1)) u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases l : u<3
    · exact (round true (copies m)).2 u l
    rw [show u=3+(u-3) by omega,repeating]
    exact ih _ (by omega)

theorem endless (m u : Nat) : Active (atStep (tape m false) u) := by
  by_cases l : u<depth m
  · exact (arrival ..).2 _ l
  rw [show u=depth m+(u-depth m) by omega,atStep,plus,
    show iterateSource next _ _=_ from (arrival m false).1]
  exact live _ _

def WritesPair (s : Config program) :=
  s.tape.head?=some true ∧ program.rules s.phase=[false,true]

private theorem pair (b : Bool) (w : Word) :
    WritesPair (atStep (block b++w) 2) := by
  cases b <;> exact ⟨rfl,rfl⟩

private theorem laterPair (i : Nat) (m : Nat) (w : Word) (h : i<m) :
    WritesPair (atStep (copies m++w) (3*i+2)) := by
  induction i generalizing m w with
  | zero =>
    cases m with
    | zero => omega
    | succ m => rw [copies,List.append_assoc];exact pair ..
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [copies,List.append_assoc,show 3*(i+1)+2=3+(3*i+2) by omega,atStep,plus,
        show iterateSource next _ 3=_ from (round true (copies m++w)).1,List.append_assoc]
      exact ih _ _ (by omega)

theorem writes (m : Nat) (b : Bool) (i : Nat) (h : i≤m) :
    WritesPair (atStep (tape m b) (3*i+2)) := by
  rw [tape,List.append_assoc]
  cases i with
  | zero => exact pair ..
  | succ i =>
    rw [show 3*(i+1)+2=3+(3*i+2) by omega,atStep,plus,
      show iterateSource next _ 3=_ from (round b (copies m++[!b])).1,List.append_assoc]
    exact laterPair _ _ _ h

theorem forever (m i : Nat) : WritesPair (atStep (copies (m+1)) (3*i+2)) := by
  induction i with
  | zero => exact pair ..
  | succ i ih => rw [show 3*(i+1)+2=3+(3*i+2) by omega,repeating];exact ih

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
