import Rule30.Plan.Pass

/-!
A fixed cyclic tag table. Each initial eight-bit block appends
another eight-bit block, so the three data labels control a command
only after a second pass of arbitrary length. Reading a generated one
at phase 3 writes a new one. It reaches phase 6 or phase 7 according
to the third label. Phase 6 is marked. Phase 7 starts unbounded growth.
-/
namespace Rule30.HiddenTile.Script
open CTS (Program Config initial next)

abbrev Word := List Bool
def pre : Word := [false,false,false,false,false,true,false,false]
def made : Word := [false,true,false,false,false,false,false,false]
def grow : Word := [false,false,false,false,false,false,false,true]

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w++copies w n

def program : Program where
  size := 8
  positive := by decide
  rules := fun i => match i.val with
    | 0 => [false]
    | 1 => [true,false,false]
    | 2 => [false]
    | 3 => [true]
    | 5 => made
    | 7 => grow++grow
    | _ => []

def target : Plan.Target where
  prog := program
  mark := ⟨6,by decide⟩
  width := 16
  expands := by decide
  fits := by decide +kernel

def word (n : Nat) (a b c : Bool) := copies pre n++[a,b,c]
def tail (a b c : Bool) : Word :=
  (if a then [false] else []) ++ (if b then [true,false,false] else []) ++
  (if c then [false] else [])

abbrev State := Config program
def three (w : Word) : State := ⟨⟨3,by decide⟩,w⟩
def start (w : Word) := initial program w
def go (x : State) := iterateSource next x
def eye (x : State) := x.phase.val==6 && x.tape.head?==some true

theorem mark (x : State) : target.marked x ↔ eye x=true := by
  rw [Plan.Target.marked,eye,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  rw [Fin.ext_iff];rfl

theorem add (x : State) (n k : Nat) : go x (n+k)=go (go x n) k := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    exact ih (next x)

theorem back (w : Word) (n : Nat) : copies w n++w=copies w (n+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,copies,List.append_assoc,ih]

theorem length (w : Word) (n : Nat) : (copies w n).length=w.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

structure Span (x : State) (t : Nat) (y : State) : Prop where
  endAt : go x t=y
  clear : ∀ i<t, eye (go x i)=false

theorem Span.join {x y z : State} {m n : Nat} (h : Span x m y) (g : Span y n z) :
    Span x (m+n) z := by
  constructor
  · rw [add,h.endAt,g.endAt]
  intro i hi
  by_cases l : i<m
  · exact h.clear i l
  rw [show i=m+(i-m) by omega,add,h.endAt]
  exact g.clear _ (by omega)

theorem Span.result {x y : State} {m : Nat} (h : Span x m y) (t : Nat) :
    eye (go x t)=true ↔ m≤t ∧ eye (go y (t-m))=true := by
  by_cases l : t<m
  · rw [h.clear t l];simp [show ¬m≤t by omega]
  rw [show t=m+(t-m) by omega,add,h.endAt]
  simp [show m≤t by omega]

private theorem eight (i : Nat) (l : i<8) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega

theorem first (w : Word) : Span (start (pre++w)) 8 (start (w++made)) := by
  constructor
  · simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow]
    decide
  intro i hi
  rcases eight i hi with h|h|h|h|h|h|h|h <;> subst i <;>
    first | rfl | simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow,eye]

theorem second (w : Word) : Span (three (made++w)) 8 (three w) := by
  constructor
  · simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow]
    apply Fin.ext; simp only [Fin.val_mk]; decide
  intro i hi
  rcases eight i hi with h|h|h|h|h|h|h|h <;> subst i <;>
    first | rfl | simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow,eye]

theorem third (w : Word) : Span (start (grow++w)) 8 (start (w++(grow++grow))) := by
  constructor
  · simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow]
    decide
  intro i hi
  rcases eight i hi with h|h|h|h|h|h|h|h <;> subst i <;>
    first | rfl | simp [go,iterateSource,CTS.next,initial,start,three,program,pre,made,grow,eye]

theorem firstPass (n : Nat) (w : Word) :
    Span (start (copies pre n++w)) (8*n) (start (w++copies made n)) := by
  induction n generalizing w with
  | zero => simp [copies];exact ⟨rfl,by omega⟩
  | succ n ih =>
    rw [copies,List.append_assoc,show 8*(n+1)=8+8*n by omega]
    have g := (first (copies pre n++w)).join (by
      rw [List.append_assoc];exact ih (w++made))
    rw [List.append_assoc,←copies] at g
    exact g

theorem secondPass (n : Nat) (w : Word) :
    Span (three (copies made n++w)) (8*n) (three w) := by
  induction n with
  | zero => exact ⟨rfl,by omega⟩
  | succ n ih =>
    rw [copies,List.append_assoc,show 8*(n+1)=8+8*n by omega]
    exact (second _).join ih

theorem data (w : Word) (a b c : Bool) :
    Span (start (a::b::c::w)) 3 (three (w++tail a b c)) := by
  constructor
  · cases a <;> cases b <;> cases c <;>
      simp [go,iterateSource,CTS.next,initial,start,three,program,tail,List.append_assoc]
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h|h|h <;> subst i <;>
    cases a <;> cases b <;> cases c <;> rfl

theorem passes (n : Nat) (a b c : Bool) :
    Span (start (word n a b c)) (16*n+3) (three (tail a b c)) := by
  rw [show 16*n+3=8*n+3+8*n by omega]
  exact ((firstPass n [a,b,c]).join (data _ a b c)).join (secondPass _ _)

theorem turn (n : Nat) :
    Span (start (copies grow (n+1))) 8 (start (copies grow (n+2))) := by
  have h := third (copies grow n)
  rw [←List.append_assoc,back,back] at h
  exact h

theorem silent (k : Nat) (t : Nat) : eye (go (start (copies grow (k+1))) t)=false := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    by_cases l : t<8
    · exact (turn k).clear t l
    rw [show t=8+(t-8) by omega,add,(turn k).endAt]
    exact ih _ (by omega) (k+1)

theorem empty (x : State) (nil : x.tape=[]) (t : Nat) : eye (go x t)=false := by
  induction t with
  | zero => simp [go,iterateSource,eye,nil]
  | succ t ih =>
    change eye (go (next x) t)=false
    rw [show next x=x by rw [CTS.next,nil]]
    exact ih

theorem small : ∀ a b c, ∀ t : Fin 5,
    eye (go (three (tail a b c)) t.val)=true ↔
      t.val=3 ∧ a=false ∧ b=true ∧ c=false := by decide +kernel

theorem quiet (a b c : Bool) (u : Nat) :
    eye (go (go (three (tail a b c)) 5) u)=false := by
  cases a <;> cases b <;> cases c
  all_goals first | exact empty _ rfl _ | exact silent 1 u

theorem exact (n : Nat) (a b c : Bool) (t : Nat) :
    target.marked (go (start (word n a b c)) t) ↔
      t=16*n+6 ∧ a=false ∧ b=true ∧ c=false := by
  rw [mark,(passes n a b c).result]
  by_cases l : t-(16*n+3)<5
  · have h := small a b c ⟨t-(16*n+3),l⟩
    dsimp only at h
    rw [h,←and_assoc]
    exact and_congr (by omega) Iff.rfl
  rw [show t-(16*n+3)=5+(t-(16*n+3)-5) by omega,add _ 5,quiet]
  simp [show t≠16*n+6 by omega]

end Rule30.HiddenTile.Script
