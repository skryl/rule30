import Rule30.DoubleRelayBobbinTrackPostBatch

/-! A single row can support every finite record in sequence. Its
western side is given by a pointwise rule, with no periodicity claim.
One moving clock on that row reads the source at every command. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackTriplet (init stream)
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def row : Row := fun j => (part h (-j).toNat).x j

theorem fixed (n : Nat) (j : Int) (l : j≥(log h n).west) :
    (part h n).x j=row h j := by
  rcases Nat.le_total n (-j).toNat with a | a
  · exact (frozen h a).2 j l
  have u := length h (-j).toNat
  exact ((frozen h a).2 j (by unfold Record.west;omega)).symm

theorem literal : Header P w (row h) :=
  fun j l => (part h (-j).toNat).data j l

theorem reached (n : Nat) :
    (log h n).west ≤ (part h n).clock.tap n := by
  have a := rank h n
  have l := (part h n).clock.decreasing (show n<3*(log h n).rank+1 by omega)
  exact Int.le_trans (batch h n).covered (Int.le_of_lt l)

theorem fresh (n : Nat) :
    Ruler.frame (row h) ((gate P w).P*2^n) ((part h n).clock.tap n)≠
      row h ((part h n).clock.tap n) := by
  have l := reached h n
  intro e
  apply ((part h n).clock.change n).1
  exact (Ruler.same (fixed h n) _ _ l).trans (e.trans (fixed h n _ l).symm)

def clock : Clock where
  x := row h
  P := (gate P w).P
  d := 38
  E := 0
  H := header (literal h)
  B n := (part h n).clock.distance n
  L n := fresh h n

theorem all (n : Nat) :
    (log h n).valid (clock h) P w ∧
    (log h n).seen (row h) (prior P w (log h n).rank) (stream P w (log h n).rank) :=
  ⟨(batch h n).validOn h rfl rfl (fixed h n),
    (log h n).survives (fixed h n) (batch h n).test⟩

theorem appointments :
    (∀j,bit (clock h) P w j=stream P w j) ∧
    (∀i j,i<j → tick (clock h) P w i<tick (clock h) P w j ∧
      pin (clock h) P w i<pin (clock h) P w j) ∧
    ∀n,(init w).length+20+n≤(log h n).rank ∧
      (log h n).stop<(log h (n+1)).date ∧
      (log h n).valid (clock h) P w ∧
      (log h n).seen (row h) (prior P w (log h n).rank) (stream P w (log h n).rank) :=
  ⟨read _ h,fun _ _ => ordered _ h,fun n=>⟨rank h n,(later h n).2.1,all h n⟩⟩

/-- The written bit and the earlier high are both evaluated on the
same row using the same clock, including its final western cells. -/
theorem generated (n : Nat) :
    let d := log h n
    let c := clock h
    ∃j<d.rank,Landing.written P w d.rank j (run (row h) d.date d.site) ∧
      tick c P w j<d.date ∧ run (row h) (tick c P w j) (pin c P w j)=true := by
  intro d c
  have g : (init w).length≤d.rank := by have e := rank h n;unfold d;omega
  obtain ⟨j,l,r⟩ := Landing.generated h g
  have a := all h n
  have e : run (row h) d.date d.site=stream P w d.rank := a.2.1
  have f : tick c P w d.rank=d.date := a.1.1
  rw [e]
  exact ⟨j,l,r,Nat.lt_of_lt_of_eq (ordered c h l).1 f,(read c h j).trans r.1⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
