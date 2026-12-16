import Rule30.TrackLyricLiteral

/-! Direct positive reports after the original tape has been consumed.
Both stationary detectors admit arbitrary data east of the packet.
The mask is identical on every installation and every input width. -/
namespace Rule30.TrackLyric.Literal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid
open Penta.Toll.East.StrikeGrid.Fifo
open Interval (source rings)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 700

def eligible (w : Word) :=
  w.length%4=1 ∧ 5≤w.length ∧
    (w.length≤21 ∨ ∃a b c,Interval.selected w=Interval.band a b c)

variable {w : Word}

theorem criterion (q : eligible w) : event w ↔ rings w := by
  obtain ⟨h,l,g|⟨a,b,c,e⟩⟩ := q
  · exact (Interval.small h l g).symm
  rw [event,Interval.criterion h e l,e,Interval.missing]

theorem allWords (w u : Word) (t : Nat) :
    Plate.alarm.fires (run ((install w).row u) t) ↔ event w ∧ dates w 69537 t := by
  rw [install,Masked.plate,positions,Masked.dates,Weave.length]
  rfl

theorem plate (q : eligible w) (u : Word) (t : Nat) :
    Plate.alarm.fires (run ((install w).row u) t) ↔ rings w ∧ dates w 69537 t := by
  rw [allWords,criterion q]

theorem oneSite (q : eligible w) (u : Word) (t : Nat) :
    Sparse.probe ((install w).row u) t ↔ rings w ∧ dates w 70515 t := by
  rw [install,Masked.oneSite,positions,criterion q,Masked.dates,Weave.length]
  rfl

theorem oneBit (q : eligible w) (t : Nat) :
    run ((install w).row []) t (Leap.site t)=true ↔ rings w ∧ dates w 69556 t := by
  rw [install,Masked.oneBit,positions,criterion q,Masked.dates,Weave.length]
  rfl

theorem late (q : eligible w) (u : Word) (cut : Nat) :
    (∃j,cut≤j ∧ Triple (source w) j) ↔
      ∃t,cut≤t ∧ t<max cut (524288*(8*w.length))+524288 ∧
        Plate.alarm.fires (run ((install w).row u) t) := by
  constructor
  · rintro ⟨j,_,r⟩
    let d := (cut+454750)/524288-8*w.length
    exact ⟨524288*(8*w.length+d)+69537,by unfold d;omega,by unfold d;omega,
      (plate q u _).mpr ⟨⟨j,r⟩,d,rfl⟩⟩
  rintro ⟨t,_,_,g⟩
  have r := ((plate q u t).mp g).1
  have n : w≠[] := List.ne_nil_of_length_pos (by have := q.2.1;omega)
  have x := (Latch.occurs Interval.payload (false,w) n).mp r
  obtain ⟨k,l⟩ := Latch.periodic Interval.payload (false,w) x
  exact ⟨k+40*cut,by omega,(l cut).2⟩

theorem alias (u : Word) (t : Nat) :
    ¬rings Interval.miss ∧ rings Interval.hit ∧
    (Plate.alarm.fires (run ((install Interval.miss).row u) t) ↔
      Plate.alarm.fires (run ((install Interval.hit).row u) t)) := by
  have h := Interval.alias u t
  refine ⟨h.1,h.2.1,?_⟩
  rw [allWords,allWords,dates,dates,
      show Interval.miss.length=Interval.hit.length by decide +kernel]
  simp only [show event Interval.miss by unfold event;decide +kernel,
             show event Interval.hit by unfold event;decide +kernel]

end Rule30.TrackLyric.Literal
