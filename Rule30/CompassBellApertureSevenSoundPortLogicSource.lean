import Rule30.CompassBellApertureSevenSoundPortLogicCut

/-!
A single program bit and two data bits. Every two-letter input
is admitted for each of the two tables. All four infinite runs
reach a common tape at command seven and write forever.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass.Queue

def program (p : Bool) : CTS.Program :=
  ⟨5,by decide,fun i=>match i.val with
    | 0 => [p]
    | 1 => [true]
    | 2 => [false,true]
    | 3 => []
    | _ => [false,true]⟩

def tape (a b : Bool) := [a,b]
def source (p a b : Bool) := Flare.Focus.Path.state (program p) (tape a b)
def empty (p a b : Bool) := Halts CTS.next CTS.halted (CTS.initial (program p) (tape a b))
def accepts (p a b : Bool) := (!a && !b) || (a && !p)
def index (a b : Bool) := if a then (if b then 4 else 3) else 2

variable (p a b : Bool)

theorem stops (e : accepts p a b=true) :
    Flare.Focus.Path.live (program p) (tape a b) (index a b) ∧
    CTS.halted (source p a b (index a b)) := by
  have q : ∀p a b,accepts p a b=true →
      (∀i : Fin (index a b),(source p a b i.val).tape≠[]) ∧
      (source p a b (index a b)).tape=[] := by decide +kernel
  exact ⟨fun i l=>(q p a b e).1 ⟨i,l⟩,(q p a b e).2⟩

def loop (p : Bool) : CTS.Config (program p) := ⟨⟨2,by change 2<5;decide⟩,[true]⟩

theorem cyclic (e : accepts p a b=false) (n : Nat) :
    source p a b (7+5*n)=loop p := by
  induction n with
  | zero => cases p <;> cases a <;> cases b <;> first | rfl | contradiction
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,source,Flare.Focus.Path.state,Flare.Focus.Path.plus]
    rw [source,Flare.Focus.Path.state] at ih
    rw [ih];cases p <;> rfl

theorem nonempty (e : accepts p a b=false) (i : Nat) : ¬CTS.halted (source p a b i) := by
  by_cases r : i<7
  · have q : ∀p a b,accepts p a b=false → ∀k : Fin 7,(source p a b k.val).tape≠[] :=
      by decide +kernel
    exact q p a b e ⟨i,r⟩
  let k := (i-7)/5
  let u := (i-7)%5
  have g := cyclic p a b e k
  rw [source,Flare.Focus.Path.state] at g
  have q : ∀p,∀i : Fin 5,(iterateSource CTS.next (loop p) i.val).tape≠[] := by decide +kernel
  rw [show i=7+5*k+u by unfold k u;omega,source,Flare.Focus.Path.state,Flare.Focus.Path.plus,g]
  exact q p ⟨u,by unfold u;omega⟩

theorem productive (e : accepts p a b=false) (n : Nat) :
    ∃i, n≤i ∧ source p a b i=loop p ∧ (source p a b (i+1)).tape=[false,true] := by
  have g := cyclic p a b e n
  refine ⟨_,show n≤7+5*n by omega,g,?_⟩
  rw [source,Flare.Focus.Path.state] at g
  rw [source,Flare.Focus.Path.state,Flare.Focus.Path.plus,g]
  rfl

theorem decision : empty p a b ↔ accepts p a b=true := by
  constructor
  · rintro ⟨i,h⟩
    cases e : accepts p a b
    · exact False.elim (nonempty p a b e i h)
    rfl
  exact fun e=>⟨_,(stops p a b e).2⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
