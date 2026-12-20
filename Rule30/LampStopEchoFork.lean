import Rule30.LampStopEchoVertical
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkAlarm

/-!
One physical gate at tick 6 chooses between an ordinary infinite
clock and a finite pulse count. Two samples of one fixed site
detect the choice. Bounds on the witness time are for verification.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x : Row} {w B : Nat}

theorem columnBound (a : Armed x w B) (j : Int) (l : j+↑w= -1895) :
    ∃s,start B+12≤s+1896 ∧ s+1896≤start B+5335 ∧ Break x j s := by
  obtain ⟨t,_,p,h⟩ := reachesAt a (j-25)
  have z : moves (j-25) w B≤3*(B/56)+9 ∧
      (j-25-markAt w B (moves (j-25) w B)).toNat≤223 := by
    unfold moves markAt
    omega
  obtain ⟨u,c,d⟩ := escape a.2.2 (by omega) h
  obtain ⟨s,g,f⟩ := periodBreak a.2.2 (by omega) d
  unfold showAt at p
  refine ⟨s,?_,by unfold start Post.start;omega,f⟩
  apply Classical.byContradiction
  intro e
  apply f
  rw [waiting a j (by omega) (by omega),waiting a j (by omega) (by omega)]
  exact Classical.byContradiction (referenceClock w j (by omega) _)

theorem atFork (o : Fork.Op) :
    (o.test=false → ∀s, ¬Break (Fork.align o) (-1136) s) ∧
    (o.test=true → ∃s,o.date+12≤s+1896 ∧ s+1896≤o.date+5335 ∧
      Break (Fork.align o) (-1136) s) := by
  obtain ⟨d,a⟩ := Fork.control (o:=o) (by decide : 2≤36)
    (Fork.supply 36 _) (Fork.wires 36 _)
  have z : o.port + -1136 + ↑(36+o.rays : Nat)= -1895 := by
    unfold Fork.Op.port place
    omega
  have r (s : Nat) : Break (Fork.align o) (-1136) s ↔
      Break (Fork.ready o) (o.port + -1136) s := by
    simp only [Break,Fork.align,HiddenTile.Fir.view_run,HiddenTile.Fir.view]
  constructor
  · exact fun b s u=>noBreak (d b) _ (by omega) s ((r s).mp u)
  intro b
  obtain ⟨s,l,u,q⟩ := columnBound (a b) _ z
  exact ⟨s,l,u,(r s).mpr q⟩

theorem hear (o : Fork.Op) :
    (∃s,Break (Fork.align o) (-1136) s) ↔ (o.u || !o.v)=true := by
  constructor
  · rintro ⟨s,f⟩
    change o.test=true
    cases e : o.test with
    | false => exact False.elim ((atFork o).1 e s f)
    | true => rfl
  intro b
  obtain ⟨s,_,_,f⟩ := (atFork o).2 b
  exact ⟨s,f⟩

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
