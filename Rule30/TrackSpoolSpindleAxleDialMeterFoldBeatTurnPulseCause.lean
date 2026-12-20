import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseModify

/-!
All data-dependent writes from the alternate signed program, on
one continuation of the actual register. The edit does not replace
a timing pulse, a switch, or any counter cell.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has)
open Bank (Mark)
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

variable {z : Row} {i e j : Int} {x y b p d v : Bool} {n k m T L t r : Nat}
  {s : State} {u : ListOf}

theorem append (s : State) (k r : Nat) : exec (exec s k) r=exec s (k+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [exec,ih,Nat.add_succ,exec]

def cutRow (z : Row) (T l t : Nat) (i : Int) (d : Bool) (k : Nat) :=
  Rule30.run (Stock.alteredAt z T l t i d) (time k-(1+t))

theorem changed (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (a : ∀d,0≤Meter.count u d) (l : 0<u.length) (w : Row) (p x y d : Bool)
    (r : k≤(Meter.count u d).toNat) :
    let c := Stock.polls T u.length
    let q := coupled z w e T u p x y
    Has (cutRow q T u.length t i d (c+k)) (site (c+k)) 5
      (sample (init p x y) (c+(Meter.count u d).toNat) (c+k) (Meter.value u d)).bits := by
  obtain ⟨f,_,_,m⟩ := Stock.space T l
  have s := h.early
  obtain ⟨r0,r1⟩ := fresh h g o a l w p x y d
  let c := Stock.polls T u.length
  let j := Stock.round T
  have u0 := visit r0 r1 (k:=c-j+k) (by unfold c j;omega)
  rw [sample,append,show Stock.round T+(c-j+k)=c+k by unfold j c;omega,
    show decide (c-j+k=Stock.polls T u.length-Stock.round T+(Meter.count u d).toNat)=
      decide (c+k=c+(Meter.count u d).toNat) by
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];unfold c j;omega] at u0
  dsimp only
  intro f0 e0
  rw [cutRow,Stock.alteredAt,show time (Stock.polls T u.length+k)-(1+t)=
      age (Stock.round T)-t+(144+12288*(c-j+k)) by
      unfold time tick c j;unfold age at *;omega,run_add,
      Stock.branch _ _ _ _ _ _ (by omega),Guard.probe,
      show -1-↑(age (Stock.round T))+(site (Stock.polls T u.length+k)+↑f0)-
        ↑(144+12288*(c-j+k):Nat)=201-195+↑f0 by unfold site siteAt age c j;omega]
  exact u0 f0 e0

theorem rawMark (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (a : ∀d,0≤Meter.count u d) (w : Row) (p x y : Bool) :
    Rule30.run (coupled z w e T u p x y) (1+t) (Stock.probe T u.length t i)=b := by
  have c := h.place
  have r := (linked g o h.boot (a b) w p x y).keeps.front t (i+6) (by omega)
  rw [Stock.copy,Stock.home,focus,view,←Ruler.add,frame,
    show -(Stock.shift (Stock.port T u.length) (Stock.start T u.length))+(i+6)+↑(1+t:Nat)=
      Stock.probe T u.length t i by unfold Stock.probe Stock.point Guard.pin;omega] at r
  exact r.trans h.raw

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
