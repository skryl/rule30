import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoModify

/-!
A generated bit of an upstream signed program can drive the
terminal arithmetic even if it is replaced in flight. The
intervention changes one cell of the existing run at age t.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has)
open Bank (Mark)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300

def probe (T l t : Nat) (i : Int) := point (Stock.port T l) (Stock.start T l) t i
def cutRow (z : Row) (T l t : Nat) (i : Int) (d : Bool) (k : Nat) :=
  Rule30.run (Guard.trial z t (probe T l t i) d) (time k-t)

variable {z : Row} {i e : Int} {b d : Bool} {k T L t : Nat} {s : Pulse.State} {u : ListOf}

theorem fresh (h : Mark z T t L i b) (a : ∀d,0≤Meter.count u d) (l : 0<u.length)
    (s : Pulse.State) (d : Bool) :
    let w := coupled z T u s
    let r := Stock.round T
    let c := checkpoint w (Stock.port T u.length) (Stock.start T u.length)
      t i d (age r)
    let m := Stock.polls T u.length-r+(Meter.count u d).toNat
    At c 201 (128*m) (Meter.value u d) ∧
      Has (frame c 102) 6 51 (seed (exec s r)) := by
  obtain ⟨f,r,u0,n⟩ := Stock.space T l
  have j := h.early
  have c := h.place
  obtain ⟨v,r0⟩ := across h.boot 128 u (a b)
  have b' := Guard.sentAt (m:=128) h (a d) f (by unfold age;omega) r
  unfold Stock.port at u0
  unfold Stock.polls Stock.start at n
  have u' := revise (Zero.pending r0) v (by omega) (by omega) r b' s
  have z0 := ready (Stock.sync (Zero.pending r0) v) s
  exact z0.later (by omega) (saved _ (by omega) (by unfold Stock.port;omega) _ _) u'

theorem response (h : Mark z T t L i b) (a : ∀d,0≤Meter.count u d) (l : 0<u.length)
    (s : Pulse.State) (d : Bool) (r : k≤(Meter.count u d).toNat) :
    let c := Stock.polls T u.length
    let q := coupled z T u s
    Has (cutRow q T u.length t i d (c+k)) (site (c+k)) 5
      (bits (exec s (c+k)) (decide (k=(Meter.count u d).toNat)) (Meter.value u d)) := by
  obtain ⟨f,_,_,m⟩ := Stock.space T l
  have j0 := h.early
  obtain ⟨r0,r1⟩ := fresh h a l s d
  let c := Stock.polls T u.length
  let j := Stock.round T
  have u0 := visit r0 r1 (k:=c-j+k) (by unfold c j;omega)
  rw [←execAdd,show Stock.round T+(c-j+k)=c+k by unfold j c;omega,
    show decide (c-j+k=Stock.polls T u.length-Stock.round T+(Meter.count u d).toNat)=
      decide (k=(Meter.count u d).toNat) by
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];unfold c j;omega] at u0
  dsimp only
  intro f0 e0
  rw [cutRow,show time (Stock.polls T u.length+k)-t=
      age (Stock.round T)-t+(144+12288*(c-j+k)) by
      unfold time c j;unfold age at *;omega,run_add]
  change _=Rule30.run (Rule30.run (alter _ (Stock.port T u.length) (Stock.start T u.length) t i d)
    (age (Stock.round T)-t)) _ _
  rw [branch _ _ _ _ _ _ (by omega),Guard.probe,
      show -↑(age (Stock.round T))+(site (Stock.polls T u.length+k)+↑f0)-
        ↑(144+12288*(c-j+k):Nat)=201-195+↑f0 by unfold site time age c j;omega]
  exact u0 f0 e0

theorem rawMark (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (a : ∀d,0≤Meter.count u d) (s : Pulse.State) :
    Rule30.run (coupled z T u s) t (probe T u.length t i)=b := by
  have c := h.place
  have r := (linked g o h.boot (a b) s).keeps.front t (i+6) (by omega)
  rw [restore,home,focus,view,frame,
    show -(Stock.shift (Stock.port T u.length) (Stock.start T u.length))+(i+6)+↑t=
      probe T u.length t i by unfold probe point Guard.pin;omega] at r
  exact r.trans h.raw

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
