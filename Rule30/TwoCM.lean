import Rule30.TwoMachine

/-! The fall-through CM2 convention of Dudenhefner, FSCD 2022,
Definition 2. A missing instruction halts. We may stutter there
because only reachability of a halted state matters. -/
namespace Rule30.Two.CM
set_option Elab.async false

inductive Op where
  | incX | incY | decX (dest : Nat) | decY (dest : Nat)
  deriving Repr, DecidableEq

abbrev Table := List Op
abbrev State := Config Nat

def finished (p : Table) (s : State) : Prop := p.length≤s.pc

def next (p : Table) (s : State) : State :=
  match p[s.pc]? with
  | none => s
  | some .incX => ⟨s.pc+1,s.x+1,s.y⟩
  | some .incY => ⟨s.pc+1,s.x,s.y+1⟩
  | some (.decX dest) =>
    if s.x=0 then ⟨s.pc+1,0,s.y⟩ else ⟨dest,s.x-1,s.y⟩
  | some (.decY dest) =>
    if s.y=0 then ⟨s.pc+1,s.x,0⟩ else ⟨dest,s.x,s.y-1⟩

abbrev Label (p : Table) := Fin (p.length+1)
def index (p : Table) (i : Nat) : Label p := ⟨min i p.length, by omega⟩
def start (p : Table) (s : State) : Config (Label p) := ⟨index p s.pc,s.x,s.y⟩
def program (p : Table) (i : Label p) : Instr (Label p) :=
  let succ := index p (i.val+1)
  match p[i.val]? with
  | none => .halt
  | some .incX => .incX succ
  | some .incY => .incY succ
  | some (.decX dest) => .decX (index p dest) succ
  | some (.decY dest) => .decY (index p dest) succ

theorem simulate (p : Table) (s : State) :
    step (program p) (start p s)=start p (next p s) ∧
    (stopped (program p) (start p s) ↔ finished p s) := by
  rcases s with ⟨i,x,y⟩
  by_cases e : i<p.length
  · have z : (index p i).val=i := Nat.min_eq_left (by omega)
    simp only [step,stopped,start,next,program,z,finished,List.getElem?_eq_getElem e]
    cases p[i] <;> simp [e,Nat.not_le_of_lt e]
    all_goals split <;> simp_all
  have h : (index p i).val=p.length := Nat.min_eq_right (by omega)
  simp [step,stopped,start,next,program,h,finished,List.getElem?_eq_none (Nat.le_refl p.length),List.getElem?_eq_none (Nat.le_of_not_lt e),
    Nat.le_of_not_lt e]

theorem run (p : Table) (s : State) (n : Nat) :
    iterateSource (step (program p)) (start p s) n=start p (iterateSource (next p) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,iterateSource,(simulate ..).1,ih]

theorem correct (p : Table) (s : State) :
    Halts (step (program p)) (stopped (program p)) (start p s) ↔ Halts (next p) (finished p) s := by
  apply exists_congr
  intro n
  rw [run,(simulate ..).2]

/-- Finite run in the partial machine. There is no step at a missing instruction. -/
inductive Terminates (p : Table) : State → Prop where
  | stop {s} (h : p.length≤s.pc) : Terminates p s
  | go {s} (h : s.pc<p.length) (tail : Terminates p (next p s)) : Terminates p s

theorem partialRun (p : Table) (s : State) :
    Halts (next p) (finished p) s ↔ Terminates p s := by
  constructor
  · rintro ⟨n,e⟩
    induction n generalizing s with
    | zero => exact .stop e
    | succ n ih =>
      by_cases h : s.pc<p.length
      · exact .go h (ih (next p s) e)
      exact .stop (Nat.le_of_not_lt h)
  intro h
  induction h with
  | stop f => exact ⟨0,f⟩
  | go _ _ ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨n+1,e⟩

/-- Dudenhefner's Example 3. The jump to 4 is outside the three instructions. -/
def example3 : Table := [.decX 4,.incX,.decX 0]

theorem example3_result (x y : Nat) :
    Terminates example3 ⟨0,x,y⟩ ↔ 0<x := by
  cases x with
  | succ x => exact iff_of_true (.go (by change 0<3;decide) (.stop (by change 3≤4;decide))) (by omega)
  | zero =>
    have loop (n : Nat) : ¬finished example3
        (iterateSource (next example3) ⟨0,0,y⟩ n) := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        match n with
        | 0 => change ¬3≤0;decide
        | 1 => change ¬3≤1;decide
        | 2 => change ¬3≤2;decide
        | n+3 => exact ih n (by omega)
    rw [←partialRun]
    exact iff_of_false (fun ⟨n,e⟩ => loop n e) (by omega)

end Rule30.Two.CM
