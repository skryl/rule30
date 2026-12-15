import Rule30.HiddenTileWillowClock

/-! A single clock for misses and generated launches. The visible
apertures include the table sample one tick after each launch. -/
namespace Rule30.HiddenTile.Willow
set_option maxRecDepth 4000
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)
open Birch (Reads At)
open Spruce (child)
open Ruler (frame)
open Fir (view)
open Watched.Control.Motion.Vault.Ray (walk)

def tape (x : Row) := view (run x 6) (-184)
def occupied (x : Row) :=
  ∃t,reader.RawMove [1,0] x t ∧ reader.Mark 2 1 (frame x (2*t))
def Event (x : Row) (b : Bool) :=
  Reads reader x 0 0 [b] ∧ Reads reader x (Spruce.delay b) 3 (child b)
def band (x : Row) (k m : Nat) :=
  (∀i : Int,↑k<i → i≤35 → x i=reader.row m i) ∧ frame x 1 36=true

variable {x : Row} {s b : Bool} {n j k m t r : Nat} {w : Word}

theorem band.reads (h : band (frame x (2*n)) k m)
    (r : reader.E+m=launch j w) (a : reader.tap (precision j w)=↑k) :
    Reads reader x n j w := by
  refine ⟨?_,?_⟩
  · have e := (reader.parsed r j w).mpr ⟨rfl,rfl⟩
    rw [Clock.parse,Clock.check,reader.band] at e ⊢
    intro i u v
    rw [a] at u
    rw [h.1 i u v]
    rw [←a] at u
    exact e i u v
  change [frame (frame x (2*n)) 1 36]=[true]
  rw [h.2]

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

theorem Event.duration (h : Event x s) (t : Nat) :
    reader.RawMove [1,0] (frame x 0) t ↔ t=Spruce.delay s := by
  have g := h.1
  have e : reader.rawWait [1,0] (frame x 0) 0 s []=Spruce.delay s := by
    have v : reader.table 1 (frame x 0)=[true] := g.2
    rw [Clock.rawWait,show [1,0].sum=1 by rfl,v]
    cases s <;> decide
  constructor
  · rintro ⟨k,a,u,z,rfl⟩
    obtain ⟨rfl,r⟩ := Flare.Late.unique z g.1
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    exact e
  rintro rfl
  exact ⟨0,s,[],g.1,e.symm⟩

theorem Event.moves (h : Event x s) :
    ¬reader.Mark 2 1 (frame x 0) ∧
    (CTS.next (CTS.initial Spruce.program [s])).tape=Spruce.child s ∧
    (reader.Mark 2 1 (frame x (2*Spruce.delay s)) ↔ s=true) := by
  refine ⟨fun m => (by decide : ¬0/3%2=1) ((command h.1).mp m).1,?_,?_⟩
  · cases s <;> rfl
  rw [command h.2]
  cases s <;> decide

theorem Event.value (g : Event x b) : occupied x ↔ b=true := by
  have a (t : Nat) : reader.RawMove [1,0] x t ↔ t=Spruce.delay b := by
    simpa only [Ruler.origin] using g.duration t
  constructor
  · rintro ⟨t,e,h⟩
    rw [(a _).mp e] at h
    exact g.moves.2.2.mp h
  exact fun e => ⟨Spruce.delay b,(a _).mpr rfl,g.moves.2.2.mpr e⟩

theorem Event.source (g : Event x b) :
    occupied x ↔ Halts CTS.next Spruce.target.marked (CTS.initial Spruce.program [b]) :=
  g.value.trans (Spruce.source b).symm

theorem Event.stopped (g : Event x false) (t : Nat) :
    ¬reader.RawMove [1,0] (frame x 6) t := Flare.Late.emptyStops g.2.1 _ _

end Rule30.HiddenTile.Willow
