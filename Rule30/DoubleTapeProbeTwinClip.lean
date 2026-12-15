import Rule30.DoubleTapeProbeTwinObserve

/-! A finite detector cone can sit in the growing western gap.
Keep both marked distances and choose the detector horizon
independently of the data. At a selected visit, an early marker
can be inserted by editing exactly one initial site. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Observe
open Ruler Two.Feedback
set_option Elab.async false

def reserve (i through : Nat) := (shift i).toNat+through
def clipped (x : Row) (a i through : Nat) := trim (reserve i through) a x
def seed (a i : Nat) (early : Bool) :=
  let x := source a i (i+1)
  if early then flip x (east i) else x
def count (i : Nat) (early : Bool) := if early then i else i+1
def station (a i through : Nat) (early : Bool) := board (clipped (seed a i early) a i through) i

variable {x : Row} {a i n through t : Nat}

theorem clip (x : Row) (a i : Nat) (le : t≤through) :
    Five.detector.fires (run (board (clipped x a i through) i) t) ↔
      Five.detector.fires (run (board x i) t) := by
  have agree (j : Int) (lo : -64≤j) :
      run (board (clipped x a i through) i) t j=run (board x i) t j := by
    apply light_cone
    intro k low _
    rw [board,board,Five.FromRay.position,Five.FromRay.position,
      ←show shift i=Five.FromRay.distance (-17) (tick i) Five.Joint.accept by rfl,
      clipped,trim,if_neg (by unfold limit west reserve;omega)]
  have s : Five.detector.start= -64 := by rfl
  exact ⟨fun h j => (agree _ (by rw [s];omega)).symm.trans (h j),
    fun h j => (agree _ (by rw [s];omega)).trans (h j)⟩

theorem Loaded.clipped (h : Loaded x a i n) (le : i≤n) (through : Nat) :
    let y := Observe.clipped x a i through
    Distances y (reserve i through) a n ∧
    (∀ t≤through, Five.detector.fires (run (board y i) t) ↔ t=date i ∧ flag a i n=true) ∧
    (∀ j≤n, Distances (front y i (ticks j)) (reserve i through) (a+j) (n-j)) := by
  have q := h.reg.truncate (reserve i through)
  refine ⟨q,fun t v => (clip x a i v).trans (h.alarm le t),?_⟩
  intro j hj
  rw [physical]
  exact q.advance hj

theorem seed.loaded (a i : Nat) (early : Bool) : Loaded (seed a i early) a i (count i early) := by
  cases early
  · exact source.loaded ..
  exact (source.loaded a i (i+1)).shorten (m:=i) (by omega)

theorem station.single (a i through : Nat) (j : Int) :
    station a i through true j≠station a i through false j ↔ j=east i+shift i := by
  let x := source a i (i+1)
  have e : clipped (flip x (east i)) a i through=flip (clipped x a i through) (east i) := by
    funext k
    by_cases q : k=east i
    · have r : ¬k≤limit (reserve i through) a := by unfold limit west east at *;omega
      simp only [clipped,trim,flip,if_neg r]
    simp [clipped,trim,flip,q]
  change board (clipped (flip x (east i)) a i through) i j≠
    board (clipped x a i through) i j ↔ _
  rw [e,board.single]

theorem station.ready (a i through : Nat) (early : Bool) :
    let x := clipped (seed a i early) a i through
    Distances x (reserve i through) a (count i early) ∧
    (∀ j≤count i early, Distances (front x i (ticks j)) (reserve i through) (a+j)
      (count i early-j)) ∧
    (∀ t≤through, Five.detector.fires (run (station a i through early) t) ↔
      t=date i ∧ flag a i (count i early)=true) := by
  have f : i≤count i early := by unfold count;split <;> omega
  obtain ⟨q,r,s⟩ := (seed.loaded a i early).clipped f through
  exact ⟨q,s,r⟩

/-- Residue two selects the live zero test. Other residues give
the other three unary Boolean functions by flag.table. -/
theorem station.zero (a i : Nat) (phase : (a+i)%4=2) (early : Bool) (le : t≤through) :
    Five.detector.fires (run (station a i through early) t) ↔
      t=date i ∧ early=true := by
  rw [(station.ready a i through early).2.2 t le,flag.table,phase]
  cases early <;> simp [count]

theorem station.event (a i through : Nat) (phase : (a+i)%4=2) (early : Bool)
    (room : date i≤through) :
    (∃ t≤through, Five.detector.fires (run (station a i through early) t)) ↔
      early=true := by
  constructor
  · rintro ⟨t,v,h⟩
    exact ((station.zero a i phase early v).mp h).2
  intro h
  exact ⟨date i,room,(station.zero a i phase early room).mpr ⟨rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Observe
