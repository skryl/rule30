import Rule30.DoubleRelayBobbinTrackPostDovetailTile

/-! Dispatch one actual generated head of the selected job. The western receiver uses a constant high permit. Its first gate and the intervened copies use the physical moving bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Tile
variable {α : Type} (t : Tile) (s : Service α) (a : α) (n : Nat)
local notation "C" => t.clock s a
local notation "W" => s.payload a

def index := t.stop+1000+(s.payload a).length+n

def order : Record :=
  let i := s.rank (t.index s a n)
  ⟨i,Reader.tick C s.source W i,(Reader.pin C s.source W i-164).toNat,n⟩

local notation "D" => t.order s a n
local notation "I" => Record.rank (t.order s a n)
local notation "B" => heads s.source W I

def output := Mask.row (C).x (D).date (D).hops true
def issue : Tile := ⟨(D).stop,t.output s a n⟩

theorem boundary : t.stop+1000+(W).length+n≤I := s.high (t.index s a n)

theorem rawPin :
    164<Reader.pin C s.source W I := by
  have l := (Reader.interval C (s.ongoing a) I).1
  have u := Resume.size C I
  have f := Resume.gap_le C I
  have z := Resume.depth C (3*I+1)
  have d : (C).d=38 := rfl
  unfold Resume.gap at f
  unfold Clock.tap at z
  unfold Reader.pin Clock.tap
  omega

theorem hops : 0<(D).hops := by
  have q := t.rawPin s a n
  change 0<(Reader.pin C s.source W I-164).toNat
  omega

theorem site : Reader.pin C s.source W I=(D).site := by
  have l := t.rawPin s a n
  change _=(164:Int)+↑(Reader.pin C s.source W I-164).toNat
  omega

theorem cut : Post.start (D).date (D).hops=(C).tap (3*I+1) := by
  change (D).site-↑(Reader.tick C s.source W I)=_
  rw [←t.site s a n,Reader.pin,Int.add_sub_cancel]

theorem room :
    (D).west≤(C).tap (3*I+1) ∧ (C).tap (3*I+1)<t.edge ∧
    t.stop<(D).date ∧ I<(D).date := by
  have l := t.boundary s a n
  have r := Resume.depth C (3*I+1)
  have q : (C).d=38 := rfl
  have f := t.site s a n
  have p := t.rawPin s a n
  have e := (D).before
  have w : Reader.tick C s.source W I=(D).date := rfl
  unfold Reader.pin at p f
  unfold Record.west edge
  omega

theorem emitted :
    run (C).x (D).date (D).site=B := by
  rw [←t.site s a n]
  exact Reader.read C (s.ongoing a) I

theorem heard :
    (D).seen (t.output s a n) true B := by
  have l := t.hops s a n
  have r := Mask.ready (C).x (D).date (D).hops true
  have q := Mask.toggle (C).x (D).date (D).hops true
  have u := Mask.invert (C).x (D).date (D).hops true
  have e : run (C).x (D).date (here (D).hops)=B := t.emitted s a n
  rw [e] at r q u
  refine ⟨(Mask.raw (C).x (D).date (D).hops true).trans e,Mask.flag ..,?_,
    ⟨Mask.crossed q l,fun j _ => Mask.reported q l j⟩,
    ⟨Mask.crossed u l,fun j _ => Mask.reported u l j⟩⟩
  constructor
  · rw [Record.receipt,run_add]
    exact Mask.crossed r l
  intro j _
  rw [Record.receipt,Nat.add_assoc,Nat.add_assoc,Fast.marker,TagRelay.Apex.Beacon.shift,
    ←Nat.add_assoc _ 482 j]
  exact Mask.reported r l j

end Tile

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
