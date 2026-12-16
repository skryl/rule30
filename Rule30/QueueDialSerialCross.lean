import Rule30.QueueDialSerialAlarm

/-! All later carrier crossings, including the exact generated head ray, store the cumulative parity. No clock phase is reset by the interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)


variable (u : Pairs) (f : Nat → Bool) (i : Nat)

theorem size (l : i≤5*u.length+1) :
    234*i+78≤Weft.gap u ∧ 160≤base u i := by
  have a := (Weft.enough u).1
  have g := (Weft.enough u).2.2
  unfold base
  omega

theorem shiftCross (m : Nat) (l : 234*i+78≤m) :
    cross m=156*i+cross (m-234*i) := by
  rw [cross,cross,show (m-234*i)%78=m%78 by omega]
  omega

theorem transmitted (m : Nat) (l : 234*i+78≤m) :
    path u f i (Weft.contact u m) (Weft.cell u m)=answer u f i := by
  have p := shiftCross i m l
  have a : Weft.contact u m=date u i+cross (m-234*i) := by unfold Weft.contact date;omega
  have z : Weft.cell u m=base u i-↑(m-234*i:Nat)+↑(cross (m-234*i)) := by
    unfold Weft.cell base;omega
  rw [a,z,future]
  exact read (stored u f i) _ (by omega)

theorem time (l : i<5*u.length+1) :
    Weft.start u<whenAt u i ∧ whenAt u i<Weft.meeting u ∧
    (sameBits u=true → whenAt u i<Weft.visit u (Weft.rank u)) := by
  have a := (size u (i+1) l).1
  have p := shiftCross (i+1) (Weft.gap u) a
  have g : Weft.start u<Weft.delay u := Weft.opened u
  have d : whenAt u i<Weft.meeting u := by
    unfold whenAt date Weft.meeting Weft.contact
    omega
  exact ⟨by unfold whenAt date Weft.launch Weft.opening;omega,d,
    fun h => Nat.lt_trans d ((Weft.inside u).2 h)⟩

theorem identity :
    whenAt u i=Weft.contact u (200+234*i) ∧ whereAt u i=Weft.cell u (200+234*i) := by
  have a : cross (200+234*i)=156*i+134 := by
    rw [shiftCross i _ (by omega),show 200+234*i-234*i=200 by omega,show cross 200=134 by decide +kernel]
  unfold whenAt whereAt date base Weft.contact Weft.cell;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
