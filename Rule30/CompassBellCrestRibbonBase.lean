import Rule30.CompassBellCrestRelay

/-!
A list of ordered pairs of raw Boolean operands for the four-case
physical test. The statement compares only the first failure.
An all-clear conclusion also covers an empty source queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare.Relay (program target atStep Active plus)
open Relay (FirstMark)

abbrev Slots := List (Bool × Bool)
def normal : Bool × Bool := (false,true)
def slot (s : Slots) (i : Nat) := s[i]?.getD normal
def Clean (s : Slots) := ∀ i, slot s i=normal
def Fault (s : Slots) (i : Nat) := slot s i≠normal ∧ ∀ j<i, slot s j=normal
def Safe (w : Word) := ∀ j, ¬target.marked (atStep w j)
def Outcome (w : Word) (s : Slots) :=
  (Safe w ∧ Clean s) ∨ ∃ i, FirstMark w (3*i+1) ∧ Fault s i

def Triple (w u : Word) :=
  atStep w 3=Queue.Flare.Relay.start u ∧ ∀ j<3, Active (atStep w j)

variable {s : Slots} {w u : Word} {i : Nat} {p : Bool × Bool}

theorem clean : Clean [] := by intro i;simp [slot]

theorem quiet (h : ∀ j, Active (atStep w j)) (e : Clean s) :
    Outcome w s :=
  Or.inl ⟨fun j => (h j).2,e⟩

theorem Fault.inside (h : Fault s i) : i<s.length := by
  by_cases e : i<s.length
  · exact e
  exact False.elim (h.1 (by simp [slot,List.getElem?_eq_none (show s.length≤i by omega)]))

theorem front (x : Bool) (w : Word) : FirstMark (x::true::w) 1 := by
  refine ⟨?_,?_⟩
  · intro j h
    rw [show j=0 by omega]
    exact ⟨(by intro e;cases e),fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  cases x <;> exact ⟨rfl,rfl⟩

theorem singleton : FirstMark [true] 1 := by
  refine ⟨?_,⟨rfl,rfl⟩⟩
  intro j h
  rw [show j=0 by omega]
  exact ⟨(by intro e;cases e),fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩

theorem hit (h : FirstMark w 1) (f : p≠normal) : Outcome w (p::s) :=
  Or.inr ⟨0,h,f,fun _ l => by omega⟩

theorem Triple.after (h : Triple w u) (j : Nat) : atStep w (3+j)=atStep u j := by
  rw [atStep,plus,show iterateSource CTS.next _ 3=_ from h.1];rfl

theorem Triple.shift (h : Triple w u) (g : Outcome u s) : Outcome w (normal::s) := by
  rcases g with ⟨q,e⟩|⟨i,m,f⟩
  · left
    constructor
    · intro j
      by_cases l : j<3
      · exact (h.2 _ l).2
      rw [show j=3+(j-3) by omega,h.after]
      exact q _
    rintro (_|j)
    · rfl
    exact e j
  right
  refine ⟨i+1,?_,f.1,?_⟩
  · constructor
    · intro j l
      by_cases z : j<3
      · exact h.2 _ z
      rw [show j=3+(j-3) by omega,h.after]
      exact m.1 _ (by omega)
    rw [show 3*(i+1)+1=3+(3*i+1) by omega,h.after]
    exact m.2
  rintro (_|j) l
  · rfl
  exact f.2 _ (by omega)

private theorem emptyLater (s : CTS.Config program) (z : s.tape=[]) (j : Nat) :
    ¬target.marked (iterateSource CTS.next s j) := by
  have p : CTS.next s=s := by rw [CTS.next,z]
  have r : iterateSource CTS.next s j=s := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterateSource,p,ih]
  rw [r];intro f
  have d := f.2
  rw [z] at d;contradiction

theorem safeNil : Safe [] := emptyLater (Queue.Flare.Relay.start []) rfl

theorem safeZero : Safe [false] := by
  intro j
  cases j with
  | zero => exact fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)
  | succ j => exact emptyLater (CTS.next (Queue.Flare.Relay.start [false])) rfl j

theorem safeZeros : Safe [false,false] := by
  intro j
  match j with
  | 0 => exact fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)
  | 1 => exact fun z => (by have : some false=some true := z.2;contradiction)
  | j+2 => exact emptyLater (CTS.next (CTS.next (Queue.Flare.Relay.start [false,false]))) rfl j

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
