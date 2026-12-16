import Rule30.QueueDialSkateCycle

/-! Every command of the finite, infinite and compiled trajectories retains its exact schedule under the bounded-speed pair of probes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
open Gauge (boot scale root age rear)

def path (p : CTS.Program) (x : Row) (scale : Nat) (w : Word) : Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r => boot scale w t h r
  | n+1,t,h,r =>
    ∃u d i k,path p x scale w n u i k ∧
      move i k (frame x u) (p.rules (Cursor.slot p n)) d h r ∧ t=u+d

variable (p : CTS.Program) (w : Word)

def reports (n : Nat) :=
  ∃t h r,path p (root p w) (Gauge.scale p w) w n t h r ∧ read h (frame (root p w) t) true

theorem samePath (n t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    path p (root p w) (Gauge.scale p w) w n t h r ↔
    Gauge.path p (root p w) (Gauge.scale p w) w n t h r := by
  induction n generalizing t h r with
  | zero => rw [path,Gauge.path]
  | succ n ih =>
    have old := fun i (l : i<n) => ready i (by omega)
    rw [path,Gauge.path]
    refine exists_congr fun u => exists_congr fun d => exists_congr fun i => exists_congr fun k => ?_
    rw [ih _ _ _ old]
    apply and_congr_right
    intro g
    obtain ⟨rfl,rfl,rfl⟩ := (Gauge.route _ _ _ _ _ _ old).mp g
    rw [sameMove p w n (ready n (by omega))]

theorem route (n t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    path p (root p w) (Gauge.scale p w) w n t h r ↔
      t=age p w n ∧ h=Gauge.front p w n ∧ r=rear p w n :=
  (samePath _ _ _ _ _ _ ready).trans (Gauge.route _ _ _ _ _ _ ready)

theorem result (n t h r : Nat) (live : flow p w n≠[])
    (g : path p (root p w) (Gauge.scale p w) w n t h r) (c : Bool) :
    let y := (Bearing.code p).row w
    race (h*2) (frame y (1+t+h*4)) (frame y (1+t+h*6)) c ↔
      (flow p w n).head?=some c := by
  intro y
  obtain ⟨rfl,rfl,rfl⟩ := (route p w n _ _ _ (fun i e => Gauge.prior _ _ _ live i (by omega))).mp g
  let h := Gauge.front p w n
  let a := age p w n
  change race (h*2) (frame ((Bearing.code p).row w) (1+a+h*4))
    (frame ((Bearing.code p).row w) (1+a+h*6)) c ↔ _
  rw [Ruler.add _ (1+a) (h*4),Ruler.add _ (1+a) (h*6),←Gauge.physical,←first,sameRead _ _ _ live]
  cases e : flow p w n with
  | nil => exact False.elim (live e)
  | cons b v => rw [Gauge.listen _ _ n b v e];simp [eq_comm]

theorem correct (n : Nat) (live : flow p w n≠[]) :
    reports p w n ↔ (flow p w n).head?=some true := by
  rw [←Gauge.correct _ _ n live,reports,Gauge.reports]
  have old := fun i (l : i<n) => Gauge.prior _ _ _ live i (by omega)
  refine exists_congr fun t => exists_congr fun h => exists_congr fun r => ?_
  rw [samePath _ _ _ _ _ _ old]
  apply and_congr_right
  intro g
  obtain ⟨rfl,rfl,rfl⟩ := (Gauge.route _ _ _ _ _ _ old).mp g
  exact sameRead _ _ n live _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
