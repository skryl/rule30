import Rule30.TrackChimeFrostResult

/-! A radius-one product rule. The two registers of a crossing
occupy adjacent sites. This makes every operand visible at the
destination of the next update. -/
namespace Rule30.TrackChime.Frost.Grid
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin)
open Fabric (Small)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Pair := Bool × Bool
abbrev Post := Option (Slate.Stage × Slate.Stage)

structure Tile (p : CTS.Program) where
  bit : Bool
  tip : Bool
  post : Post
  wires : Pair
  reg : Slate.Cell p
  letter : Option (Mail p)

theorem finite (p : CTS.Program) : Small (Tile p) := by
  refine Fabric.onto (fun v : Bool × Bool × Post × Pair × Slate.Cell p × Option (Mail p) =>
    Tile.mk v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) ?_
  exact fun s => ⟨(s.bit,s.tip,s.post,s.wires,s.reg,s.letter),rfl⟩

def feed (r : Post) (v : Pair) : Post × Pair :=
  match r with
  | none => (none,true,true)
  | some (a,b) =>
    let g := Slate.localStep a v.1
    let h := Slate.localStep b v.2
    (some (g.1,h.1),g.2,h.2)

variable {p : CTS.Program}

def store (l c : Tile p) : Slate.Cell p :=
  match l.letter with
  | some m => (Slate.advance l.reg m.1 l.bit).1
  | none =>
    match c.letter with
    | some m => (cross (c.reg,l.reg) m c.bit l.bit).1.2
    | none => l.reg

def deliver (l c r : Tile p) : Option (Mail p) :=
  if l.tip then
    let v := (feed r.post r.wires).2
    some (Slate.inject p v.1 v.2,false)
  else
    match r.letter with
    | some m => some (cross (r.reg,c.reg) m r.bit c.bit).2
    | none => none

def rule (l c r : Tile p) : Tile p :=
  ⟨localRule l.bit c.bit r.bit,l.tip,(feed l.post l.wires).1,
    (feed r.post r.wires).2,store l c,deliver l c r⟩

def evolve (x : Int → Tile p) : Nat → Int → Tile p
  | 0 => x
  | t+1 => fun i => rule (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))

theorem projection (x : Int → Tile p) (t : Nat) (i : Int) :
    (evolve x t i).bit=run (fun j => (x j).bit) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolve,rule,run,Rule30.step,ih]

def silent (p : CTS.Program) : Tile p :=
  ⟨false,false,none,(true,true),blankCell p,none⟩

theorem quiescent (p : CTS.Program) : rule (silent p) (silent p) (silent p)=silent p := rfl

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def load (u n : Nat) : Post :=
  some (Slate.loadedAt (Slate.widthChain p w) u n,Slate.loadedAt (Divider.parts p w) u n)

def input (u n : Nat) : Pair :=
  (Slate.partway (Slate.widthChain p w) u n,Slate.partway (Divider.parts p w) u n)

omit layout in
theorem feeding (u n : Nat) :
    feed (load p w u n) (input p w u n)=(load p w u (n+1),input p w (u+1) n) := by
  simp only [feed,load,input,Slate.tick]

def startup (x : Int) : Post × Pair :=
  if 0≤x ∧ x≤2*↑(origin p w) ∧ x%2=0 then
    let s := x.toNat/2
    let u := origin p w-s
    (if s=0 then none else load p w u s,input p w u s)
  else (none,true,true)

def seed (x : Int) : Tile p :=
  let b := startup p w x
  ⟨row p w x,decide (x=0),b.1,b.2,blankCell p,
    if x=0 then some (boot p w 0,false) else none⟩

theorem tails (x : Int) (h : x<0 ∨ 2*↑(origin p w)<x) : seed p w x=silent p := by
  have e : row p w x=false := by
    rcases h with l|l
    · exact (edge p w).2 _ (by omega)
    exact beyond _ _ _ (by omega)
  simp [seed,silent,e,startup,show x≠0 by omega,
    show ¬(0≤x ∧ x≤2*↑(origin p w) ∧ x%2=0) by omega]

def inRow := evolve (seed p w)

theorem next (t : Nat) (x : Int) :
    inRow p w (t+1) x=rule (inRow p w t (x-1)) (inRow p w t x) (inRow p w t (x+1)) := rfl

theorem raw (t : Nat) (x : Int) :
    (inRow p w t x).bit=run (row p w) t x := projection (seed p w) _ _

theorem front (t : Nat) (x : Int) : (inRow p w t x).tip=decide (x=↑t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [next,rule]
    simp only [ih,show x-1=↑t ↔ x=↑(t+1:Nat) by omega]

end Rule30.TrackChime.Frost.Grid
