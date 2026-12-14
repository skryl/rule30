import Rule30.Quad.GliderTableConnect
import Rule30.Quad.GliderRhythmRun

/-!
A chain of arbitrarily distant writes and timing tests drives
a list of literal table lookups and starts the recurring reader.
All seeds have the same two periodic tails. Their relative alignment
is computed from instruction widths alone.
-/
namespace Rule30.Quad.Glider.Table.Mixed
open Ruler

def pad (pre : Rhythm.Program) := (11*Rhythm.steps pre)%46
def door (pre : Rhythm.Program) : Int := -13273-2753*↑(pad pre)
def source (pre : Rhythm.Program) : Int := door pre+↑(Rhythm.size pre)
def seed (pre : Rhythm.Program) (gs : Program) (q : Bool) :=
  Rhythm.start (source pre) pre q (loadIn (door pre) gs)

def delay (pre : Rhythm.Program) (gs : Program) :=
  Rhythm.steps pre+2472+4228*gs.length
def shift (pre : Rhythm.Program) (gs : Program) :=
  6+pad pre+2*gs.length
def cutoff (pre : Rhythm.Program) (gs : Program) :=
  shift pre gs+delay pre gs

theorem beginTables (pre : Rhythm.Program) (gs : Program) (q : Bool) :
    Machine (frame (seed pre gs q) (Rhythm.steps pre+2472)) (door pre-3245)
      (Rhythm.fold q pre) gs := by
  have h := (Rhythm.initial (source pre) pre q (loadIn (door pre) gs)).finish
  dsimp only at h
  rw [source,Int.add_sub_cancel] at h
  rw [seed,source,add]
  exact connect h.2 h.1.pair.1 h.1.pair.2

theorem release (pre : Rhythm.Program) (gs : Program) (q : Bool) :
    Loop (frame (seed pre gs q) (delay pre gs)) (0-2753*↑(shift pre gs))
      (fold (Rhythm.fold q pre) gs) := by
  rw [delay,add,show (0:Int)-2753*↑(shift pre gs)=door pre-3245-5506*↑gs.length by
    unfold shift door;omega]
  exact (beginTables pre gs q).finish

theorem tails (pre : Rhythm.Program) (gs : Program) (q : Bool) (i : Int) :
    (i < -2753*↑(cutoff pre gs) → seed pre gs q i=left i) ∧
    (source pre+20≤i → seed pre gs q i=false) := by
  constructor
  · intro hi
    have e := Rhythm.even pre
    have z := (release pre gs q).tape.rewind
    have evenT : delay pre gs%2=0 := by unfold delay;omega
    have evenC : cutoff pre gs%2=0 := by unfold cutoff shift pad;omega
    rw [show (0:Int)-2753*↑(shift pre gs)-2753*↑(delay pre gs)=0-2753*↑(cutoff pre gs) by
      unfold cutoff;omega,skipped evenT] at z
    have a : Tape left 0 0 alternating := Tape.of_road (by intro k _;rw [Int.sub_zero];rfl)
    have b := a.jump (cutoff pre gs)
    rw [skipped evenC] at b
    have eq : (0+delay pre gs)%46=(0+2*cutoff pre gs)%46 := by
      unfold cutoff shift delay pad
      omega
    exact ((z.align eq).read i (by omega)).trans (b.read i (by omega)).symm
  intro hi
  rw [seed,Rhythm.start,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem independent (pre : Rhythm.Program) (gs : Program) (q : Bool) (i : Int)
    (hi : i≠source pre) : seed pre gs q i=seed pre gs false i :=
  Rhythm.single _ _ _ _ _ hi

end Rule30.Quad.Glider.Table.Mixed
