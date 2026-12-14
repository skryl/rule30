import Rule30.Quad.GliderBranchControl
import Rule30.Quad.GliderRhythmRun

/-! Remote memory can supply the first arithmetic bit. A finite
sequence of comparisons and lookups leads into the recurrent
lookup reader. The backgrounds do not depend on any input. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet

def elapsed (pre : Rhythm.Program) (gs : Program) := Rhythm.steps pre+2472+ticks gs
def pad (pre : Rhythm.Program) (gs : Program) := (11*elapsed pre gs)%46
def last (pre : Rhythm.Program) (gs : Program) : Int := 0-2753*↑(pad pre gs)
def first (pre : Rhythm.Program) (gs : Program) := last pre gs+↑(width gs)
def door (pre : Rhythm.Program) (gs : Program) := first pre gs+3245
def source (pre : Rhythm.Program) (gs : Program) := door pre gs+↑(Rhythm.size pre)
def cutoff (pre : Rhythm.Program) (gs : Program) := pad pre gs+elapsed pre gs

def seed (pre : Rhythm.Program) (gs : Program) (q : Bool) :=
  Rhythm.start (source pre gs) pre q (socket (door pre gs) (load (first pre gs) gs))

theorem initial (pre : Rhythm.Program) (gs : Program) (q : Bool) :
    Machine (frame (seed pre gs q) (Rhythm.steps pre+2472)) (first pre gs) (Rhythm.fold q pre) gs := by
  have h := (Rhythm.initial (source pre gs) pre q (socket (door pre gs) (load (first pre gs) gs))).finish
  dsimp only at h
  rw [source,Int.add_sub_cancel] at h
  have e := accept h.2 h.1.pair.1 h.1.pair.2
  rw [door,Int.add_sub_cancel,←add] at e
  exact ⟨e.1,e.2⟩

theorem release (pre : Rhythm.Program) (gs : Program) (q : Bool) (v : valid (Rhythm.fold q pre) gs) :
    Table.Loop (frame (seed pre gs q) (elapsed pre gs)) (last pre gs) (output (Rhythm.fold q pre) gs) := by
  have z := (initial pre gs q).exec v
  rw [first,Int.add_sub_cancel,←add] at z
  exact z

theorem forever (pre : Rhythm.Program) (gs : Program) (q : Bool) (v : valid (Rhythm.fold q pre) gs)
    (n : Nat) :
    Table.Loop (frame (seed pre gs q) (elapsed pre gs+4228*n)) (last pre gs-5506*↑n)
      (output (Rhythm.fold q pre) gs ^^ decide (n%2=1)) := by
  rw [add]
  exact (release pre gs q v).forever n

theorem tails (pre : Rhythm.Program) (gs : Program) (q : Bool) (v : valid (Rhythm.fold q pre) gs)
    (i : Int) :
    (i< -2753*↑(cutoff pre gs) → seed pre gs q i=Table.left i) ∧
    (source pre gs+20≤i → seed pre gs q i=false) := by
  constructor
  · intro hi
    have e := Rhythm.even pre
    have f := even gs
    have z := (release pre gs q v).tape.rewind
    have evenT : elapsed pre gs%2=0 := by unfold elapsed;omega
    have evenC : cutoff pre gs%2=0 := by unfold cutoff pad;omega
    rw [show last pre gs-2753*↑(elapsed pre gs)=0-2753*↑(cutoff pre gs) by unfold last cutoff;omega,
      Table.skipped evenT] at z
    have a : Table.Tape Table.left 0 0 Table.alternating := Table.Tape.of_road
      (by intro k _;rw [Int.sub_zero];rfl)
    have b := a.jump (cutoff pre gs)
    rw [Table.skipped evenC] at b
    have eq : (0+elapsed pre gs)%46=(0+2*cutoff pre gs)%46 := by
      unfold cutoff pad;omega
    exact ((z.align eq).read i (by omega)).trans (b.read i (by omega)).symm
  intro hi
  rw [seed,Rhythm.start,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem independent (pre : Rhythm.Program) (gs : Program) (q : Bool) (i : Int)
    (hi : i≠source pre gs) : seed pre gs q i=seed pre gs false i :=
  Rhythm.single _ _ _ _ _ hi

end Rule30.Quad.Glider.Branch
