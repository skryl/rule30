import Rule30.CompassBellCrestAlignedPass

/-!
The table and the input length residue determine every connection.
At depth d, either copy a raw input bit from the same position or
install zero. No reduction over the input bits occurs here.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Plan (Target)
open Pulse (Word)

variable (p : Target)

def originPhase : p.Phase := ⟨0,p.prog.positive⟩
def residue (n : Nat) := shift p (originPhase p) n

def select (r : p.Phase) (d : Nat) (q : p.Phase) : Word → Word
  | [] => []
  | b::w => (if route p r d q then b else false)::select r d (p.inc q) w

def line (w : Word) (d : Nat) :=
  select p (residue p w.length) d (originPhase p) w

def lines (w : Word) : Nat → Word
  | 0 => []
  | d+1 => lines w d++line p w d

def diagram (w : Word) := lines p w p.prog.size

theorem count (r : p.Phase) (d : Nat) (q : p.Phase) (w : Word) :
    (select p r d q w).length=w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => rw [select,List.length_cons,ih,List.length_cons]

theorem raw (r : p.Phase) (d : Nat) (q : p.Phase) (w : Word) (i : Nat) :
    (select p r d q w)[i]?=
      w[i]?.map (fun b => if route p r d (shift p q i) then b else false) := by
  induction w generalizing q i with
  | nil => simp [select]
  | cons b w ih =>
    cases i with
    | zero => rw [still p q _ (Nat.zero_mod _)];rfl
    | succ i => rw [increment];exact ih _ _

theorem single (w : Word) (d : Nat) : (line p w d).length=w.length :=
  count p _ _ _ _

theorem length (w : Word) (d : Nat) : (lines p w d).length=w.length*d := by
  induction d with
  | zero => simp [lines]
  | succ d ih => rw [lines,List.length_append,ih,single,Nat.mul_succ]

theorem layoutSize (w : Word) : (diagram p w).length=w.length*p.prog.size :=
  length p w _

theorem signal (r : p.Phase) (d : Nat) (q : p.Phase) (w : Word) :
    true∈select p r d q w ↔ (colours p q w).any (route p r d)=true := by
  induction w generalizing q with
  | nil => simp [select,colours]
  | cons b w ih =>
    rw [select,List.mem_cons,ih]
    cases b <;> cases g : route p r d q <;> simp [colours,g]

theorem selected (w : Word) (d : Nat) :
    true∈line p w d ↔ checked p (p.start w) d := by
  rw [line,signal,checked,roots,sourcePhase]
  simp [Target.start,Plan.erase_pack,residue,originPhase]

theorem beforeDepth (a : Fits p) (w : Word) (d : Nat) :
    true∉lines p w d ↔ Before p (p.start w) d := by
  induction d with
  | zero =>
    exact iff_of_true (by simp [lines]) (fun _ l => by omega)
  | succ d ih =>
    rw [lines,List.mem_append,selected,comparison p a]
    constructor
    · intro h j l m
      exact h (.inr ⟨j,by omega,m⟩)
    rintro h (g|⟨j,l,m⟩)
    · exact (ih.mpr (fun j l => h j (by omega))) g
    exact h j (by omega) m

theorem lead (w : Word) {d k : Nat} (l : d≤k) :
    ∃ v, lines p w k=lines p w d++v := by
  induction k with
  | zero =>
    rw [show d=0 by omega];exact ⟨[],by simp⟩
  | succ k ih =>
    by_cases h : d=k+1
    · rw [h];exact ⟨[],by simp⟩
    obtain ⟨u,e⟩ := ih (by omega)
    exact ⟨u++line p w k,by rw [lines,e,List.append_assoc]⟩

theorem any (a : Fits p) (w : Word) :
    true∈diagram p w ↔ Halts CTS.next p.marked (CTS.initial p.prog w) := by
  rw [decideAligned p a,comparison p a,diagram]
  have h := p.prog.positive
  constructor
  · intro e
    apply Classical.byContradiction
    intro q
    exact ((beforeDepth p a w _).mpr (fun j l g => q ⟨j,by omega,g⟩)) e
  rintro ⟨j,l,g⟩
  apply Classical.byContradiction
  exact fun e => (beforeDepth p a w _).mp e j (by omega) g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
