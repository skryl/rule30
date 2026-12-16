import Rule30.QueueDialFlintWarm

/-! Every compiled report can be heard one moving cell to the west. A diagnostic flip on the sender reverses this event. Enabling the late report strips remains external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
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

variable (p : CTS.Program) (w : Word) (n : Nat)
def strip (c : Nat) :=
  ∃k s,opened p w n k s ∧ passed (seed p w) (s+c)

variable (g : mask w=false) (alive : flow p w n≠[])

include g alive in
theorem diagnostic (k s : Nat) (h : opened p w n k s) (c : Nat) (fit : c+91≤n+28) :
    let good := k=count w n ∧ (flow p w n).head?=some true
    (passed (seed p w) (s+c) ↔ good) ∧ (edited (seed p w) (s+c) ↔ ¬good) := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (alive e)
    | cons b v => exact ⟨b,v,rfl⟩
  obtain ⟨l,t⟩ := (windowAt p w n g alive k s).mp h
  have r : first w n+k≤target w n := by have := enough w n;unfold count at l;omega
  have q := twoWays p w n _ true b v g y (Nat.le_add_right _ k) r c fit
  have z : (first w n+k=target w n)=(k=count w n) := by apply propext;unfold count;omega
  rw [t,start,along,y,List.head?_cons,Option.some.injEq]
  simpa only [atTime,z,show lapsAt true=6 from rfl] using q

include g alive in
theorem correct (c : Nat) (fit : c+91≤n+28) :
    strip p w n c ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨k,s,h,u⟩
    exact (((diagnostic p w n g alive k s h c fit).1).mp u).2
  intro y
  have h := (windowAt p w n g alive (count w n) _).mpr ⟨Nat.le_refl _,rfl⟩
  exact ⟨_,_,h,(diagnostic p w n g alive _ _ h c fit).1.mpr ⟨rfl,y⟩⟩

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live

variable (q : Two.CM.Table) (s : Two.CM.State)

def report (j c : Nat) := strip source (input q s) (tick j) c
def admits (u : Nat) :=
  ∃j k t,opened source (input q s) (tick j) k t ∧ t≤u ∧ u<t+68

theorem valid (n t h r : Nat) :
    let w := input q s
    arrivedAt source w n t h r ↔ t=pulse source w n ∧ h=front w n ∧ r=rear source w n :=
  track _ _ _ (compiled q s) _ _ _ (fun j _ => live q s j)

theorem contact (j k t : Nat) (h : opened source (input q s) (tick j) k t) (c : Nat)
    (fit : c+91≤tick j+28) :
    let w := input q s
    let good := k=count w (tick j) ∧ (flow source w (tick j)).head?=some true
    (passed (seed source w) (t+c) ↔ good) ∧ (edited (seed source w) (t+c) ↔ ¬good) :=
  diagnostic _ _ _ (compiled q s) (live q s _) _ _ h c fit

theorem value (j c : Nat) (fit : c+91≤tick j+28) :
    report q s j c ↔ (flow source (input q s) (tick j)).head?=some true :=
  correct _ _ _ (compiled q s) (live q s _) c fit

theorem slot (j : Nat) :
    report q s j 0 ↔ (flow source (input q s) (tick j)).head?=some true :=
  value q s j 0 (by have := Dawn.Compiled.large j;omega)

theorem detected :
    (∃u,admits q s u ∧ printAt (single (seed source (input q s))) u=true) ↔
      Two.CM.Terminates q s := by
  have e := (exists_congr (slot q s)).trans (Penta.Pulse.terminates q s)
  apply Iff.trans _ e
  constructor
  · rintro ⟨u,⟨j,k,t,h,l,r⟩,f⟩
    exact ⟨j,k,t,h,u,l,r,f⟩
  rintro ⟨j,k,t,h,u,l,r,f⟩
  exact ⟨u,⟨j,k,t,h,l,r⟩,f⟩

theorem sparse (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat)
    (c : Nat → Nat) (fit : ∀j,c j+91≤tick j+28) :
    (∃j,cut≤j ∧ service j ∧ report q s j (c j)) ↔ Two.CM.Terminates q s := by
  apply Iff.trans _ (Penta.Pulse.retry q s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => value q s j _ (fit j)

theorem permanent :
    (∃i,∀j,i≤j → report q s j 0) ↔ Two.CM.Terminates q s := by
  apply Iff.trans _ (Penta.Pulse.permanent q s)
  exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => slot q s _

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
