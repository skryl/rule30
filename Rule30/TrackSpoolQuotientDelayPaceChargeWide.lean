import Rule30.TrackSpoolQuotientDelayPaceChargeWideCheck

/-!
The final sample and divider actually certify more than the first
14 bits of the common pulse. The wider prefix supports another
operation without assuming anything about the eastern continuation.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenFollow.Phase hiding layer
open Bridge (Arrival)
open LampStop.Octave.Half
open Ruler (frame)
open TagRelay.Sixteen.Ending (check)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1600

variable {x : Row} {j : Int} {n a t k b c p : Nat}

theorem step (h : Strip x j n a) (g : check k b t n a 0xffffffffffffffff c=true) :
    Strip (frame x t) j k b := by
  have e : Packet.Has (view x j) 0 n a := by
    intro i d
    rw [view,Int.zero_add]
    exact (h i d).symm
  obtain ⟨u,_⟩ := (TagRelay.Sixteen.Ending.begin e).advance g
  rw [Tap.plane] at u
  intro i l
  have v := u i l
  rw [view,Int.zero_add] at v
  exact v.symm

theorem extend (a : Arrival x (j+1194) p .low t)
    (h : Tally.Section.sample.On x (j+1194) p) :
    Strip (frame x (t+883)) j 55 high := by
  have w := (h.wait a.1).rephase a.2.2
  have f : Strip (frame x t) (j+1194-↑(1194:Nat)) 1214 (seed State.low true) :=
    HiddenTile.Pace.join w a.2.1 (parts true 18).1
  rw [show j+1194-↑(1194:Nat)=j by omega] at f
  rw [Ruler.add]
  exact step f wide

theorem arrival (x : Row) (j : Int) (v : Code) :
    Strip (frame (signal x j v) (34*(2*age v+Halve.value v))) j 55 high := by
  obtain ⟨h,a⟩ := mounted x j v
  have e := (split (u:=pack v) (v:=[]) h (by simpa using a)).1
  rw [top,Int.add_sub_cancel] at e
  have d : Tally.Placed (signal x j v) (j+1194) (46+shift (pack v)) [.sample] :=
    (Tally.installed x _ _ _).congr (fun i l => (intact x j v i l).symm)
  rw [Tally.Placed] at d
  have f := (dimensions v).1
  have u := extend e d.1
  rw [cost,(size v).1,(size v).2.1,
    show 1854+(base (pack v)+34*(bound v-sum v))+22+883=34*(2*age v+Halve.value v) by
      unfold Halve.value;omega] at u
  exact u

theorem divide (a : Arrival x j 30 .high (34*k))
    (s : Strip (frame x (34*k)) j 55 high) (h : Strip x (j-164) 164 plate) :
    Strip (frame x (time k)) (j-164) (room (parity k)) (word (parity k)) := by
  have f : Band.Idle drive x j (34*k) := a.1
  obtain ⟨u,_⟩ := Band.idle (by decide) stable h f
  have z := HiddenTile.Pace.join u s (stable (34*k)).1
  by_cases e : k%2=1
  · have eq : layer (34*k)=layer 34 := by
      unfold layer
      rw [show 34*k%68=34%68 by omega]
    rw [eq] at z
    rw [parity,decide_eq_true e,show time k=34*k+112 by unfold time;omega,Ruler.add]
    exact step z odd
  have eq : layer (34*k)=layer 0 := by
    unfold layer
    rw [show 34*k%68=0%68 by omega]
  rw [eq] at z
  rw [parity,decide_eq_false e,show time k=34*k+146 by unfold time;omega,Ruler.add]
  exact step z even

theorem large (x : Row) (j : Int) (v : Code) :
    Strip (frame (Halve.board x j v) (Halve.time v)) (j-164)
      (room (parity (Halve.value v))) (word (parity (Halve.value v))) := by
  have h := divide (arrives (place j x) j v) (arrival (place j x) j v)
    (present (y:=x) (left _ _ _))
  have r : parity (2*age v+Halve.value v)=parity (Halve.value v) := by
    rw [parity,parity,show (2*age v+Halve.value v)%2=Halve.value v%2 by omega]
  rw [←Halve.date,←r]
  exact h

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
