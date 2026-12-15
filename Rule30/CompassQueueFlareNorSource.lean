import Rule30.CompassQueueFastRaw

/-! The two inputs differ at one bit. It controls a one-symbol
append. Both tapes then issue an arbitrary number of four-symbol
appends. Those same writes recur forever in one branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Pulse (Word)
open CTS (Program Config initial next halted)

def out : Word := [false,true,false,true]

def program : Program where
  size := 4
  positive := by decide
  rules i := if i.val=2 then out else if i.val=3 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 4
  expands := by decide
  fits := by
    intro i
    change (if i.val=2 then out else if i.val=3 then [true] else []).length≤4
    split
    · decide
    split <;> decide

def start (w : Word) := initial program w
def atStep (w : Word) (u : Nat) := iterateSource next (start w) u
def Active (s : Config program) := ¬halted s ∧ ¬target.marked s

def lead (b : Bool) : Word := [true,false,false,b]
def block : Word := [true,false,true,false]
def copies : Nat → Word
  | 0 => []
  | m+1 => block ++ copies m
def written : Nat → Word
  | 0 => []
  | m+1 => out ++ written m

def tape (m : Nat) (b : Bool) := lead b ++ copies (m+1) ++ [true]
def depth (m : Nat) := 4*(m+2)
def added (b : Bool) : Word := if b then [true] else []
def after (m : Nat) (b : Bool) := true::(added b ++ written (m+1))

theorem count (m : Nat) : (copies m).length=4*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,List.length_append,ih];change 4+_=4*(m+1);omega

theorem length (m : Nat) (b : Bool) : (tape m b).length=depth m+1 := by
  rw [tape,List.length_append,List.length_append,count]
  change 4+4*(m+1)+1=4*(m+2)+1
  omega

theorem plus (s : Config program) (u v : Nat) :
    iterateSource next s (u+v)=iterateSource next (iterateSource next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem oneMore (s : Config program) (u : Nat) :
    iterateSource next s (u+1)=next (iterateSource next s u) := plus s u 1

theorem stepFour (b d : Bool) (w : Word) :
    atStep (true::false::b::d::w) 4=start (w++(if b then out else [])++added d) ∧
    ∀ u<4, Active (atStep (true::false::b::d::w) u) := by
  constructor
  · cases b <;> cases d <;>
      simp [atStep,start,initial,iterateSource,next,program,added,out,List.append_assoc] <;> decide
  intro u h
  rcases show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega with rfl|rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  · exact ⟨(by intro e;cases e),fun z => (by have g : some false=some true := z.2;contradiction)⟩
  · exact ⟨(by intro e;cases e),fun z => (by have g : (2:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  cases b <;> exact ⟨(by intro e;cases e),fun z =>
    (by have g : (3:Nat)=1 := congrArg Fin.val z.1;omega)⟩

theorem round (w : Word) :
    atStep (block++w) 4=start (w++out) ∧
    ∀ u<4,Active (atStep (block++w) u) := by
  have h := stepFour true false w
  rw [show added false=[] from rfl,List.append_nil] at h
  exact h

theorem firstBlock (b : Bool) (w : Word) :
    atStep (lead b++w) 4=start (w++added b) ∧
    ∀ u<4,Active (atStep (lead b++w) u) := by
  have h := stepFour false b w
  rw [if_neg (by decide),List.append_nil] at h
  exact h

theorem rotate (m : Nat) (w : Word) :
    atStep (copies m++w) (4*m)=start (w++written m) ∧
    ∀ u<4*m, Active (atStep (copies m++w) u) := by
  induction m generalizing w with
  | zero => simp [copies,written,atStep,iterateSource]
  | succ m ih =>
    rw [copies,List.append_assoc]
    have a := round (copies m++w)
    have g (u : Nat) : atStep (block++(copies m++w)) (4+u)=
        atStep (copies m++(w++out)) u := by
      rw [atStep,plus,show iterateSource next _ 4=_ from a.1,List.append_assoc];rfl
    constructor
    · rw [show 4*(m+1)=4+4*m by omega,g,(ih _).1,List.append_assoc];rfl
    intro u h
    by_cases l : u<4
    · exact a.2 u l
    rw [show u=4+(u-4) by omega,g]
    exact (ih _).2 _ (by omega)

theorem arrival (m : Nat) (b : Bool) :
    atStep (tape m b) (depth m)=start (after m b) ∧
    ∀ u<depth m, Active (atStep (tape m b) u) := by
  rw [tape,List.append_assoc]
  have a := firstBlock b (copies (m+1)++[true])
  have g (u : Nat) : atStep (lead b++(copies (m+1)++[true])) (4+u)=
      atStep (copies (m+1)++([true]++added b)) u := by
    rw [atStep,plus,show iterateSource next _ 4=_ from a.1,List.append_assoc];rfl
  constructor
  · rw [show depth m=4+4*(m+1) by unfold depth;omega,g,(rotate ..).1]
    rfl
  intro u h
  by_cases l : u<4
  · exact a.2 u l
  rw [show u=4+(u-4) by omega,g]
  exact (rotate ..).2 _ (by unfold depth at h;omega)

theorem generated (m : Nat) :
    (∀ u≤depth m, Active (atStep (tape m true) u)) ∧
    target.marked (atStep (tape m true) (depth m+1)) ∧
    (atStep (tape m true) (depth m+1)).tape=true::written (m+1) := by
  constructor
  · intro u h
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · exact (arrival ..).2 _ l
    rw [(arrival ..).1]
    exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  rw [atStep,oneMore,show iterateSource next _ _=_ from (arrival m true).1]
  exact ⟨⟨rfl,rfl⟩,List.append_nil _⟩

theorem back (m : Nat) : written m++out=written (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [written,List.append_assoc,ih];rfl

theorem repeating (m u : Nat) :
    atStep (after m false) (4+u)=atStep (after m false) u := by
  have g : atStep (after m false) 4=start (after m false) := by
    have e := (round (true::written m)).1
    rw [List.cons_append,back] at e
    exact e
  rw [atStep,plus,show iterateSource next _ 4=_ from g];rfl

theorem live (m u : Nat) : Active (atStep (after m false) u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases l : u<4
    · exact (round (true::written m)).2 u l
    rw [show u=4+(u-4) by omega,repeating]
    exact ih _ (by omega)

theorem endless (m u : Nat) : Active (atStep (tape m false) u) := by
  by_cases l : u<depth m
  · exact (arrival ..).2 _ l
  rw [show u=depth m+(u-depth m) by omega,atStep,plus,
    show iterateSource next _ _=_ from (arrival m false).1]
  exact live _ _

def Writes (s : Config program) :=
  s.tape.head?=some true ∧ program.rules s.phase=out

private theorem atTwo (w : Word) : Writes (atStep (block++w) 2) := ⟨rfl,rfl⟩

private theorem later (i m : Nat) (w : Word) (h : i<m) :
    Writes (atStep (copies m++w) (4*i+2)) := by
  induction i generalizing m w with
  | zero =>
    cases m with
    | zero => omega
    | succ m => rw [copies,List.append_assoc];exact atTwo ..
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [copies,List.append_assoc,show 4*(i+1)+2=4+(4*i+2) by omega,atStep,plus,
        show iterateSource next _ 4=_ from (round (copies m++w)).1,List.append_assoc]
      exact ih _ _ (by omega)

theorem writes (m : Nat) (b : Bool) (i : Nat) (h : i≤m) :
    Writes (atStep (tape m b) (4*i+6)) := by
  rw [tape,List.append_assoc,show 4*i+6=4+(4*i+2) by omega,atStep,plus,
    show iterateSource next _ 4=_ from (firstBlock b (copies (m+1)++[true])).1,List.append_assoc]
  exact later _ _ _ (by omega)

theorem forever (m i : Nat) : Writes (atStep (after m false) (4*i+2)) := by
  induction i with
  | zero => exact atTwo (true::written m)
  | succ i ih => rw [show 4*(i+1)+2=4+(4*i+2) by omega,repeating];exact ih

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
