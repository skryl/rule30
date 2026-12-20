import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnCheckpoint

/-!
The actual eastern input mark can be switched before the control
program reads it. The register is then driven by the alternate
signed sum for every subsequent data-dependent visit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open Bank (Mark)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800

def round (T : Nat) := (T+12287)/12288
def probe (T l t : Nat) (i : Int) := point (port T l) (start T l) t i
def alteredAt (z : Row) (T l t : Nat) (i : Int) (d : Bool) :=
  edit z (port T l) (start T l) t i d

variable {z : Row} {e i : Int} {T L t k : Nat} {u : ListOf} {b d : Bool}

theorem space (T : Nat) (l : 0<k) :
    T≤age (round T) ∧ age (round T)≤start T k ∧
    port T k+2*↑(age (round T))≤0 ∧ round T≤polls T k := by
  unfold polls leadTime start port epoch beginAt Bank.beginAt elapsed site
    Dial.register Bank.register Bank.start Bank.port Bank.gap span age round
  omega

theorem feed (h : Mark z T t L i b) (g : Pulse.Blank z e) (o : 0≤e)
    (s : ∀q,0≤count u q) (l : 0<u.length) (w : Row) (x y d : Bool) :
    After (checkpoint (coupled z w e T u x y) (port T u.length) (start T u.length)
      t i d (age (round T))) x y (result x y) (round T)
      (polls T u.length-round T+(count u d).toNat) (Meter.value u d) := by
  obtain ⟨a,r,p,_⟩ := space T l
  have q : port T u.length≤e := by omega
  have j := h.early
  have c := h.place
  obtain ⟨v,f⟩ := across h.boot 128 u (s b)
  have b' := Guard.sentAt (m:=128) h (s d) a (by unfold age;omega) r
  exact turned (clear g o T u) q (Zero.pending f) v (by omega) (by omega) r b' w x y

theorem after (h : Mark z T t L i b) (g : Pulse.Blank z e) (o : 0≤e)
    (s : ∀q,0≤count u q) (l : 0<u.length) (w : Row) (x y d : Bool) (r : k≤(count u d).toNat) :
    let a := coupled z w e T u x y
    let j := polls T u.length+k
    Has (Rule30.run (alteredAt a T u.length t i d) (tick 1 j-(1+t))) (siteAt j) 5
      (Guard.Octet.output (signal x (Meter.value u d) (count u d).toNat k)
        (!(result x y)) (value x y (result x y) j)) := by
  have p := feed h g o s l w x y d
  obtain ⟨a,_,_,f⟩ := space T l
  have c := h.early
  have e' := physical (by omega : t≤age (round T)) p (r:=polls T u.length-round T+k) (by omega)
  rw [show round T+(polls T u.length-round T+k)=polls T u.length+k by omega,signal,
    show decide (polls T u.length-round T+k=polls T u.length-round T+(count u d).toNat)=
      decide (k=(count u d).toNat) by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega] at e'
  exact e'

theorem rawMark (h : Mark z T t L i b) (g : Pulse.Blank z e) (o : 0≤e)
    (s : ∀q,0≤count u q) (w : Row) (x y : Bool) :
    Rule30.run (coupled z w e T u x y) (1+t) (probe T u.length t i)=b := by
  have c := h.place
  have r := (linked g o h.boot (s b) w x y).keeps.front t (i+6) (by omega)
  rw [copy,home,focus,view,←Ruler.add,frame,
    show -(shift (port T u.length) (start T u.length))+(i+6)+↑(1+t:Nat)=probe T u.length t i by
      unfold probe point Guard.pin;omega] at r
  exact r.trans h.raw

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
