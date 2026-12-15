import Rule30.DoubleRelayPortChoice

/-!
A stationary port serializes two arbitrary cyclic tag appendants.
The first appendant can be suppressed by a live bit. The second
one then comes through earlier. All instruction tables are shared.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

/-- The first appendant is nonempty. The second ends in a high bit. -/
structure Data where
  w : Word
  v : Word
  pos : 0<w.length

def lastWord (d : Data) : Word := d.v++[true]
def block (d : Data) (b : Bool) : Word := (if b then d.w else [])++lastWord d
def span (d : Data) := d.w.length+d.v.length
def turns (d : Data) := span d+3
def short (d : Data) := d.v.length+3
def atPhase (d : Data) (i : Nat) := i%turns d
def appendant (d : Data) : Nat → Word
  | 0 => d.w
  | 1 => lastWord d
  | i+2 => if i=span d then [true,true] else []

def tag (d : Data) : CTS.Program :=
  ⟨turns d,by unfold turns;omega,fun i => appendant d i.val⟩

def tape (d : Data) (b : Bool) : Nat → Word
  | 0 => [b,true]
  | 1 => true::(if b then d.w else [])
  | i+2 => (block d b).drop i

def digit (b : Bool) : Option Bool → State
  | none => 0
  | some h => if b then pending h else if h then 3 else 4

def labelAt (d : Data) (b : Bool) (p : Nat) :=
  if p=0 then pending b else digit b (tape d b p).head?

def symbol (q : State) := decide (q=2 ∨ q=3)

def choose (q : State) : State := if q=2 then 2 else if q=1 then 3 else 0
def restart (q : State) : State := if q=2 then 2 else 0

/-- A table uses the next digit of each static appendant template.
The returning register chooses the lane. Zero always remains zero. -/
def send (long brief : Option Bool) (q : State) : State :=
  if q=0 then 0 else if q.val≤2 then digit true long else digit false brief

def command (d : Data) (p : Nat) (q : State) : State :=
  if p=0 then choose q else if p=span d+2 then restart q else
    send (block d true)[p-1]? (block d false)[p-1]? q

def pop (r : Word) : Word → Word
  | [] => []
  | h::t => if h then t++r else t

theorem inside (d : Data) (n : Nat) : atPhase d n<turns d :=
  Nat.mod_lt _ (by unfold turns;omega)

theorem size (d : Data) (b : Bool) :
    (block d b).length=if b then span d+1 else d.v.length+1 := by
  cases b <;> simp [block,span,lastWord,Nat.add_assoc]

theorem finish (d : Data) (b : Bool) :
    tape d b (span d+2)=if b then [true] else [] := by
  rw [tape]
  cases b
  · have z := d.pos
    rw [List.drop_eq_nil_of_le (by rw [size];simp;unfold span;omega)];rfl
  simp only [block,if_true,lastWord,span,List.drop_append,List.drop_left]

theorem decodes (d : Data) (b : Bool) (p : Nat) :
    (labelAt d b p=0 ↔ tape d b p=[]) ∧
      symbol (labelAt d b p)=((tape d b p).headD false) := by
  by_cases v : p=0
  · subst p;cases b <;> simp [labelAt,pending,symbol,tape]
  rw [labelAt,if_neg v]
  cases h : tape d b p with
  | nil => cases b <;> decide
  | cons c cs => cases b <;> cases c <;> simp [digit,pending,symbol]

theorem zero (d : Data) (p : Nat) : command d p 0=0 := by
  simp [command,choose,restart,send]

theorem choose_digit (b : Bool) (long brief : Option Bool) (h : Bool) :
    send long brief (digit b (some h))=digit b (if b then long else brief) := by
  cases b <;> cases h <;> rfl

theorem blank (w : Word) : pop [] w=w.tail := by
  cases w with
  | nil => rfl
  | cons h w => cases h <;> simp [pop]

theorem advances (d : Data) (b : Bool) (p : Nat) (l : p<span d+2) :
    command d p (labelAt d b p)=labelAt d b (p+1) ∧
      pop (appendant d p) (tape d b p)=tape d b (p+1) := by
  match p with
  | 0 => cases b <;> simp [labelAt,command,choose,tape,pop,appendant,digit,pending]
  | 1 =>
    rw [command,if_neg (by omega),if_neg (by omega),labelAt,if_neg (by omega),tape,
      List.head?_cons,choose_digit,labelAt,if_neg (show 1+1≠0 by omega),tape,List.head?_drop]
    cases b <;> exact ⟨rfl,rfl⟩
  | i+2 =>
    rw [command,if_neg (by omega),if_neg (by omega),labelAt,if_neg (by omega),tape,
      labelAt,if_neg (by omega),tape,appendant,if_neg (by omega),blank,List.tail_drop,
      List.head?_drop,List.head?_drop,show i+2-1=i+1 by omega]
    refine ⟨?_,rfl⟩
    cases e : (block d b)[i]? with
    | none =>
      have z : (block d b).length≤i := List.getElem?_eq_none_iff.mp e
      rw [List.getElem?_eq_none (show (block d b).length≤i+1 by omega)]
      rfl
    | some h => rw [choose_digit];cases b <;> rfl

theorem wrap (d : Data) (b : Bool) :
    command d (span d+2) (labelAt d b (span d+2))=(if b then labelAt d true 0 else 0) ∧
      pop (appendant d (span d+2)) (tape d b (span d+2))=(if b then tape d true 0 else []) := by
  rw [command,if_neg (by omega),if_pos rfl,labelAt,if_neg (by omega),finish,appendant,if_pos rfl]
  cases b <;> exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
