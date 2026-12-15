import Rule30.ForwardLoomBeaconRead

/-! The reader issues a unique raw transition and reaches a full
empty or marked parse. The same ray contains the marked head on
a long job and a low bit in the empty parse on either short job. -/
namespace Rule30.ForwardLoom.Beacon
open HiddenTile
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)
open Birch (Reads)
open CTS (next)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules j := if j.val=0 then [true] else if j.val=1 then [false,true] else [false]

theorem programLoaded : reader.Loaded program := by
  change [frame (HiddenTile.Mast.row header) 1 (0+↑(41:Nat)),
    frame (HiddenTile.Mast.row header) 1 (0+↑(42:Nat)),
    frame (HiddenTile.Mast.row header) 1 (0+↑(43:Nat)),
    frame (HiddenTile.Mast.row header) 1 (0+↑(44:Nat))]=[true,false,true,false]
  rw [top.run,top.run,top.run,top.run]
  decide

variable {x : Row} {s : Job} {n j : Nat} {w : Word}

theorem command (h : Reads reader x n j w) :
    reader.Mark 3 1 (frame x (2*n)) ↔ j/3%3=1 ∧ w.head?=some true := by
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

def age (s : Job) := 2*delay (bit s)

theorem Window.literal (h : Window x s) :
    reader.table 4 (frame x 0)=[true,false,true,false] := by
  change [frame (frame x 0) 1 (0+↑(41:Nat)),frame (frame x 0) 1 (0+↑(42:Nat)),
    frame (frame x 0) 1 (0+↑(43:Nat)),frame (frame x 0) 1 (0+↑(44:Nat))]=_
  rw [Ruler.origin]
  have p (i : Nat) (l : 41≤i) (u : i≤44) :=
    front (i:=i) (t:=1) h (by omega) (by have := short s;omega)
  rw [p _ (by decide) (by decide),p _ (by decide) (by decide),
    p _ (by decide) (by decide),p _ (by decide) (by decide)]
  cases s with
  | none => decide
  | some v => cases v <;> decide

theorem Window.lastLiteral {v : Bool} (h : Window x (some v)) :
    reader.table 4 (frame x (age (some v)))=Fast.raw program := by
  let r := age (some v)
  change [frame (frame x r) 1 (0+↑(41:Nat)),frame (frame x r) 1 (0+↑(42:Nat)),
    frame (frame x r) 1 (0+↑(43:Nat)),frame (frame x r) 1 (0+↑(44:Nat))]=_
  have u : r≤98 := by unfold r age;cases v <;> decide
  have p (i : Nat) (l : 41≤i) (f : i≤44) :=
    front (i:=i) (t:=r+1) h (by omega) (by have := short (some v);omega)
  rw [←Ruler.add,p _ (by decide) (by decide),p _ (by decide) (by decide),
    p _ (by decide) (by decide),p _ (by decide) (by decide)]
  unfold r
  cases v <;> decide +kernel

theorem Window.duration (h : Window x s) (t : Nat) :
    reader.RawMove (Fast.shape program) (frame x 0) t ↔ t=delay (bit s) := by
  have g := h.writer
  have e : reader.rawWait (Fast.shape program) (frame x 0) 0 (bit s) []=delay (bit s) := by
    rw [Clock.rawWait,show (Fast.shape program).sum=4 from rfl,h.literal]
    cases bit s <;> rfl
  constructor
  · rintro ⟨k,a,u,z,rfl⟩
    obtain ⟨rfl,r⟩ := Flare.Late.unique z g.1
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    exact e
  rintro rfl
  exact ⟨0,bit s,[],g.1,e.symm⟩

theorem Window.moves (h : Window x s) :
    ¬reader.Mark 3 1 (frame x 0) ∧
    (next (CTS.initial program [bit s])).tape=Beacon.child (bit s) ∧
    (reader.Mark 3 1 (frame x (age s)) ↔ bit s=true) := by
  refine ⟨fun m => (by decide : ¬0/3%3=1) ((command h.writer).mp m).1,?_,?_⟩
  · cases bit s <;> rfl
  rw [age,command h.child]
  cases bit s <;> decide

theorem Window.stopped (h : Window x s) (l : bit s=false) (t : Nat) :
    ¬reader.RawMove (Fast.shape program) (frame x 6) t := by
  have q := h.child
  rw [l] at q
  exact Flare.Late.emptyStops q.1 _ _

theorem Window.firstBit (h : Window x s) : x 37=bit s := by
  have e := h 37 (by have := short s;omega) (by decide)
  change x 37=_ at e
  rw [e]
  cases s with
  | none => decide
  | some b => cases b <;> decide

theorem Window.lastBit (h : Window x s) :
    run x (age s) (30+↑(age s))=bit s := by
  have v : age s≤98 := by unfold age delay;split <;> decide
  have e := front (i:=30) (t:=age s) h (by omega) (by have := short s;omega)
  change run x (age s) (30+↑(age s))=_ at e
  rw [e]
  cases s with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

end Rule30.ForwardLoom.Beacon
