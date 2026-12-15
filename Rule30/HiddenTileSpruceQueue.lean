import Rule30.HiddenTileSpruceClock

/-! The common launch either erases its singleton zero or appends
a one to be marked on the following launch. Both the decision
and the generated symbol come from physical Queue parses. -/
namespace Rule30.HiddenTile.Spruce
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)
open Birch (Reads At)
open Watched.Control.Motion.Vault.Ray (walk)
open CTS (Program initial next)

def program : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide

theorem loaded : reader.Loaded program := by
  change [frame (Mast.row header) 1 (0+↑(33:Nat))]=[true]
  rw [top.run 1 33]
  decide

theorem source (s : Bool) :
    Halts next target.marked (CTS.initial program [s]) ↔ s=true := by
  constructor
  · rintro ⟨k,h⟩
    cases s
    · cases k with
      | zero => exact False.elim ((by unfold Plan.Target.marked;decide : ¬target.marked (CTS.initial program [false])) h)
      | succ k => exact False.elim (silent (p:=target) (show CTS.halted (next (CTS.initial program [false])) from rfl) k h)
    rfl
  rintro rfl
  exact ⟨1,by unfold Plan.Target.marked;decide⟩

variable {x : Row} {s : Bool} {n j : Nat} {w : Word}

theorem command (h : Reads reader x n j w) :
    reader.Mark 2 1 (frame x (2*n)) ↔ j/3%2=1 ∧ w.head?=some true := by
  constructor
  · rintro ⟨k,v,g,p⟩
    obtain ⟨rfl,rfl⟩ := Flare.Late.unique h.1 p
    exact ⟨g,rfl⟩
  rintro ⟨g,r⟩
  cases w with
  | nil => contradiction
  | cons a w =>
    have e : a=true := Option.some.inj r
    subst a
    exact ⟨j,w,g,h.1⟩

theorem Window.duration (h : Window x s) (t : Nat) :
    reader.RawMove [1,0] (frame x 0) t ↔ t=delay s := by
  have g := h.writer
  have e : reader.rawWait [1,0] (frame x 0) 0 s []=delay s := by
    have v : reader.table 1 (frame x 0)=[true] := g.2
    rw [Clock.rawWait,show [1,0].sum=1 by rfl,v]
    cases s <;> rfl
  constructor
  · rintro ⟨k,a,u,z,rfl⟩
    obtain ⟨rfl,r⟩ := Flare.Late.unique z g.1
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    exact e
  rintro rfl
  exact ⟨0,s,[],g.1,e.symm⟩

theorem Window.moves (h : Window x s) :
    ¬reader.Mark 2 1 (frame x 0) ∧
    (next (CTS.initial program [s])).tape=Spruce.child s ∧
    (reader.Mark 2 1 (frame x (2*delay s)) ↔ s=true) := by
  refine ⟨fun m => (by decide : ¬0/3%2=1) ((command h.writer).mp m).1,?_,?_⟩
  · cases s <;> rfl
  rw [command h.child]
  cases s <;> decide

theorem Window.decides (h : Window x s) :
    (∃ t,reader.RawMove [1,0] (frame x 0) t ∧ reader.Mark 2 1 (frame x (2*t))) ↔
      Halts next target.marked (CTS.initial program [s]) := by
  rw [source]
  constructor
  · rintro ⟨t,e,g⟩
    rw [(h.duration _).mp e] at g
    exact h.moves.2.2.mp g
  intro e
  exact ⟨delay s,(h.duration _).mpr rfl,h.moves.2.2.mpr e⟩

theorem Window.stopped (h : Window x false) (t : Nat) :
    ¬reader.RawMove [1,0] (frame x 6) t :=
  Flare.Late.emptyStops h.child.1 _ _

theorem Window.firstBit (h : Window x s) : x 29=s := by
  have e := h 29 (by decide)
  change x 29=_ at e
  rw [e]
  cases s <;> decide

theorem Window.lastBit (h : Window x s) : run x 98 122=s := by
  have e := front (i:=24) (t:=98) h (by decide)
  change run x 98 122=_ at e
  rw [e]
  cases s <;> decide +kernel

end Rule30.HiddenTile.Spruce
