import Rule30.TrackRibbonStops

/-! A sufficient source grammar for the detector, stated before any
execution. Each ordinary tile is 11 or 001. A tile 01 may appear
once, anywhere. In the case with a missing bit no restriction on
the total number of tiles is needed. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def tile (b : Bool) : Word := if b then [true,true] else [false,false,true]
def stock (w : Word) := w.flatMap tile
def gap (u v : Word) := stock u ++ false::true::stock v
def issued (w : Word) := w.flatMap (Track.emit program)

theorem full (a : Bool) (v : Word) :
    issued (stock (a::v))=a::a::true::true::issued (stock v) := by
  rw [stock,List.flatMap_cons,issued,List.flatMap_append]
  cases a <;> rfl

theorem stock_width (v : Word) : (issued (stock v)).length=4*v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [full];simp only [List.length_cons,ih];omega

theorem opening (v : Word) (i : Nat) (e : i<v.length) :
    (issued (stock v))[4*i+3]?=some true := by
  induction v generalizing i with
  | nil => contradiction
  | cons a v ih =>
    rw [full]
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 4*(i+1)+3=4*i+3+1+1+1+1 by omega]
      exact ih i (by rw [List.length_cons] at e;omega)

theorem missing (u v : Word) :
    issued (gap u v)=issued (stock u) ++ false::true::true::issued (stock v) := by
  rw [gap,issued,List.flatMap_append];rfl

theorem no_gap (v : Word) (d : Nat) (e : v.length=2^d) : Drain (issued (stock v)) := by
  refine ⟨d+1,?_⟩
  rw [stock_width,e,Nat.pow_succ,Nat.pow_succ];omega

theorem gap_loop (u v : Word) : Cycle (issued (gap u v)) := by
  rw [missing]
  refine ⟨u.length+v.length,?_,?_⟩
  · simp only [List.length_append,List.length_cons,stock_width];omega
  induction u with
  | nil =>
    intro i h
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 4*(i+1)+2=4*i+3+1+1+1 by omega]
      exact opening v i (by simp at h;omega)
  | cons a u ih =>
    intro i h
    rw [full]
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 4*(i+1)+2=4*i+2+1+1+1+1 by omega]
      exact ih i (by rw [List.length_cons] at h;omega)

def permitted (w : Word) :=
  (∃v d,w=stock v ∧ v.length=2^d) ∨ (∃u v,w=gap u v)

theorem admits {gs : List Group} (e : permitted (gs.map useful)) :
    Drain (burst gs) ∨ Cycle (burst gs) := by
  change Drain (issued (gs.map useful)) ∨ Cycle (issued (gs.map useful))
  rcases e with ⟨v,d,a,b⟩|⟨u,v,a⟩
  · rw [a];exact Or.inl (no_gap v d b)
  rw [a];exact Or.inr (gap_loop u v)

theorem recognition (gs : List Group) (b : Bool) (e : permitted (gs.map useful)) :
    alarmBit.eventually (install (input gs b)) ↔ Halts CTS.next CTS.halted (source (input gs b)) :=
  detects gs b (admits e)

theorem date (gs : List Group) (b : Bool) {w : Word} {d : Nat}
    (l : gs.map useful=stock w) (k : w.length=2^d) :
    Break (install (input gs b)) (Fold.error (8*gs.length+2)) ∧
    Halts CTS.next CTS.halted (source (input gs b)) := by
  have r : Drain (burst gs) := by unfold burst;rw [l];exact no_gap w _ k
  have p := (drains r).2
  refine ⟨?_,(criterion gs b (Or.inl r)).mpr p⟩
  have t := report_phase gs b
  rw [p,Bool.not_false] at t
  rw [←(Fold.geometry _).2.2.2]
  exact Shell.broken t

theorem silent (gs : List Group) (b : Bool) {u v : Word} (l : gs.map useful=gap u v) :
    Rings (install (input gs b)) ∧ ¬alarmBit.eventually (install (input gs b)) ∧
    ¬Halts CTS.next CTS.halted (source (input gs b)) := by
  have r : Cycle (burst gs) := by unfold burst;rw [l];exact gap_loop u v
  have p := (loops r).2
  have t := report_phase gs b
  rw [p,Bool.not_true] at t
  have h := Shell.silent t
  exact ⟨h,h.safe.1,fun q => h.safe.1 ((detects gs b (Or.inr r)).mpr q)⟩

end Rule30.TrackRibbon
