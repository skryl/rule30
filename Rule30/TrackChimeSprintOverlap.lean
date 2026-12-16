import Rule30.TrackChimeSprintLast

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! A concrete obstruction to using the full fast itinerary
as simultaneous control for a running receiver. The discrepancy
is in the past cone of contact, at the stationary detector. -/

def testTick (j : Nat) := if j=0 then 0 else 2
def required (j : Nat) := decide (j=1)

variable {x y : Row} {b : Bool} {d j t m : Nat}

theorem discrepancy (l : D*D≤d) (s : j<2)
    (g : Courier.Port x (west d j y) b) :
    run x (Q*hops d+1048576*j+testTick j) (-↑d-1160)=required j := by
  obtain ⟨i,v⟩ := final l s g
  have q := stock (t:=debt j+testTick j) v
    (by unfold debt testTick;split <;> omega) (by unfold debt testTick;split <;> omega)
  have e : Rotor.Front.Pair.Compass.stock (90+(debt j+testTick j-662))
      (-515-↑(debt j+testTick j-662:Nat))=required j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel
  have a := (budget d l).2.1
  have r : elapsed d j-period (finalSpin j)+(debt j+testTick j)=
      Q*hops d+1048576*j+testTick j := by
    rw [elapsed,←(lastTurns s).2]
    have z : debt j≤3906 := by unfold debt;split <;> omega
    unfold D Q at *
    omega
  rw [Fir.view_run,view,←run_add,r,e] at q
  exact q

theorem forced (l : D*D≤d) (s : j<2) (g : Band x d j b) :
    run x (Q*hops d+1048576*j+testTick j) (-↑d-1160)=required j := by
  let v := fun i : Int => if i<0 then west d j (fun _ => false) i else x i
  have p : Courier.Port v (west d j (fun _ => false)) b := by
    refine ⟨fun i a => if_pos a,?_⟩
    intro i a
    rw [g.1 i a]
    exact (if_neg (by omega)).symm
  rw [←discrepancy l s p]
  apply light_cone
  intro i a _
  change _=(if i<0 then _ else _)
  split
  · exact g.2 _ (by unfold elapsed;unfold testTick at a;split at a <;> omega) (by assumption)
  rfl

theorem waiting (g : Octet.Armed x) (m : Nat) (s : j<2) :
    run x (1048576*m+testTick j) sensor≠required j := by
  have h := Octet.loaded g m
  unfold Octet.tape Octet.slot Octet.issue at h
  have a := Beacon.hears h (by decide) (t:=testTick j) (by unfold testTick;split <;> omega)
  have q (i : Nibble) : Fixed.tone i (testTick j)≠required j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      rw [Fixed.tone,if_neg (by unfold testTick;decide +revert)] <;> decide +kernel
  rw [run_add,a]
  exact q _

theorem conflict (l : D*D≤d) (s : j<2) (g : Octet.Armed x)
    (e : t+Q*hops d+1048576*j=1048576*m) :
    ¬Band (input x t d) d j b := by
  intro a
  have f := forced l s a
  rw [input,Fir.view_run,view,←run_add,show (276+↑d:Int)+(-↑d-1160)=sensor by
    unfold sensor;omega,
    show t+(Q*hops d+1048576*j+testTick j)=1048576*m+testTick j by omega] at f
  exact waiting g m s f

open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame

theorem incompatible {P w : Word} {H : Prop} (a : Cycle.Board P w)
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (i : Nat) (s : j<2) :
    ¬launch a i j := by
  obtain ⟨n,e⟩ := grid a h i
  apply conflict (t:=a.tick i) (m:=2*(2*n)+j) (range a h i).1 s g
  unfold Trio.date delivery at e
  omega

end Rule30.TrackChime.Sprint
