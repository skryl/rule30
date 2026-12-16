import Rule30.QueueDialDuskContact

/-! The exact shared dates hold on the fixed Penta program with raw input families. Arbitrary compiled inputs retain the external report protocol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
local notation "machine" => Penta.Binary.source
variable (P : Penta.Tape) (k : Nat)

theorem siblings : seed (machine P) (word k true)=frame (seed (machine P) (word k false)) 34 := by
  have x : initial (word k true)=initial (word k false) := by
    unfold initial;rw [equal k true,equal k false]
  have z := (uniform (machine P) (word k true) (word k false)
    ((size k true).trans (size k false).symm)).1
  funext i
  rw [encoded,frame,shifted,origin,origin,offset,offset,first,first,x,z,
    if_pos rfl,if_neg (by decide : ¬false=true),Ruler.origin,frame]
  congr 1;omega

end Trial

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)


theorem motion (t : Nat) :
    Penta.Path.site (t+1)=Penta.Path.site t ∨ Penta.Path.site (t+1)=Penta.Path.site t+1 :=
  Penta.Path.unit t

def reports (j : Nat) := ∃k,observed source (input p s) (tick j) k true

theorem valid (n t h r j : Nat) :
    let w := input p s
    reached source w n t h r j ↔ t=stamp source w n ∧ h=front w n ∧ r=rear source w n ∧ j=index source w n :=
  route source _ _ _ _ _ _ (fun j _ => live p s j)

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  heard source _ _ (live p s _)

theorem detected : (∃j,reports p s j) ↔ Two.CM.Terminates p s :=
  (exists_congr (correct p s)).trans (Penta.Pulse.terminates p s)

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => correct p s j

theorem permanent :
    (∃i,∀j,i≤j → reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  exact exists_congr fun i => forall_congr' fun j => forall_congr' fun _ => correct p s j

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
