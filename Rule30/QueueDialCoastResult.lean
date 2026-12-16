import Rule30.QueueDialCoastVeto

/-! Each probe decision is obtained on one continuous trajectory. This includes all generated Penta heads and all cofinal report retries. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word) (n : Nat)

def packet (k : Nat) (c : Bool) :=
  ∃t h r i,path p (root p w) (Gauge.scale p w) w n t h r i ∧
    test (frame (root p w) t) i h k c

theorem coupling (l : flow p w n≠[]) (k : Nat) (c : Bool) :
    packet p w n k c ↔ observed p w n k c := by
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases y : flow p w n with
    | nil => exact False.elim (l y)
    | cons b v => exact ⟨b,v,rfl⟩
  have old := fun j (u : j<n) => Gauge.prior _ _ _ l j (by omega)
  rw [result p w n b v e]
  constructor
  · rintro ⟨t,h,r,i,g,y⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (route p w _ _ _ _ _ old).mp g
    exact (found p w n b v e ..).mp y
  exact fun f => ⟨_,_,_,_,(route p w _ _ _ _ _ old).mpr ⟨rfl,rfl,rfl,rfl⟩,
    (found p w n b v e ..).mpr f⟩

theorem heard (l : flow p w n≠[]) :
    (∃k,observed p w n k true) ↔ (flow p w n).head?=some true := by
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases y : flow p w n with
    | nil => exact False.elim (l y)
    | cons b v => exact ⟨b,v,rfl⟩
  simp [result p w n b v e,e,eq_comm]

theorem generated (P : Penta.Tape) (u v : Word) (b : Bool) :
    let p := Penta.Binary.source P
    let w := Gauge.Trial.raw (u++b::v)
    let n := Gauge.Trial.command u v.length
    let h := Gauge.Trial.headGauge P u v.length
    let r := Gauge.Trial.endGauge P u v.length
    ∃t i k,path p (root p w) (Gauge.scale p w) w n t h r i ∧ observed p w n k b := by
  intro p w n h r
  have y : flow p w n=b::(!b)::false::(Gauge.Trial.generated v++Gauge.Trial.extra P u v) :=
    Gauge.Trial.cut P u v b
  have g : flow p w n≠[] := by rw [y];simp
  obtain ⟨a,d⟩ := Gauge.Trial.sizes P u v b
  exact ⟨_,_,_,(route p w n _ _ _ _ (fun j l => Gauge.prior _ _ _ g j (by omega))).mpr
    ⟨rfl,a.symm,d.symm,rfl⟩,(result _ _ _ _ _ y ..).mpr ⟨rfl,rfl⟩⟩

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

theorem family (u v : Word) (b : Bool) :
    let w := Gauge.Trial.raw (u++b::v)
    let n := Gauge.Trial.command u v.length
    let h := Gauge.Trial.headGauge Penta.Pulse.timing.P u v.length
    let r := Gauge.Trial.endGauge Penta.Pulse.timing.P u v.length
    ∃t i k,path source (root source w) (Gauge.scale source w) w n t h r i ∧ observed source w n k b :=
  generated Penta.Pulse.timing.P u v b

theorem motion (t : Nat) :
    let x := position source (input p s)
    x (t+1)=x t ∨ x (t+1)=x t+1 :=
  continuous source _ (live p s 0) t

def reports (j : Nat) := ∃k,observed source (input p s) (tick j) k true

theorem valid (n t h r : Nat) (i : Int) :
    let w := input p s
    path source (root source w) (Gauge.scale source w) w n t h r i ↔
      t=age source w n ∧ h=H source w n ∧ r=W source w n ∧ i=entry source w n :=
  route source _ _ _ _ _ _ (fun j _ => live p s j)

theorem connected (n k : Nat) (b : Bool) :
    packet source (input p s) n k b ↔ observed source (input p s) n k b :=
  coupling source _ _ (live p s n) _ _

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
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
