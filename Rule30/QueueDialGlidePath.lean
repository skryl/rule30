import Rule30.QueueDialGlideCycle

/-! The observer only reads a Boolean stream. It uses the same public clock for every input and table after startup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

def path (p : CTS.Program) (x : Nat → Bool) (z scale : Nat) (w : Word) : Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r => boot z scale w t h r
  | n+1,t,h,r =>
    ∃u i k,path p x z scale w n u i k ∧ move x u i k (p.rules (Cursor.slot p n)) t h r

variable (p : CTS.Program) (w : Word) (n : Nat)
def reached := path p (stream p w) (pad p w) (Gauge.scale p w) w n

def observed (k : Nat) (b : Bool) :=
  ∃t h r,reached p w n t h r ∧ h≠r ∧ test (stream p w) t h k b

theorem route (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    reached p w n t h r ↔ t=stamp p w n ∧ h=H p w n ∧ r=W p w n := by
  unfold reached
  induction n generalizing t h r with
  | zero => rw [path,setup]
  | succ n ih =>
    have old := fun i (l : i<n) => ready i (by omega)
    rw [path,←advanced p w n (ready n (by omega))]
    constructor
    · rintro ⟨u,i,k,g,f⟩
      obtain ⟨rfl,rfl,rfl⟩ := (ih _ _ _ old).mp g
      exact f
    exact fun f => ⟨_,_,_,(ih _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f⟩

theorem clock (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) (g : reached p w n t h r) :
    t-B (Penta.Path.lag t)-1=Gauge.age p w n := by
  obtain ⟨rfl,_,_⟩ := (route p w n _ _ _ ready).mp g
  rw [stamp,phase p w n _ (deep ..)]
  exact exposed ..

theorem result (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    observed p w n k c ↔ k=skips p w n ∧ c=b := by
  have live : flow p w n≠[] := by rw [y];simp
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have g : H p w n ≠ W p w n := (Gauge.distinct ..).mpr live
  rw [←found p w n b v y]
  constructor
  · rintro ⟨t,h,r,a,_,f⟩
    obtain ⟨rfl,rfl,rfl⟩ := (route p w _ _ _ _ old).mp a
    exact f
  exact fun f => ⟨_,_,_,(route p w _ _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,g,f⟩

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
    let m := Gauge.Trial.command u v.length
    let h := Gauge.Trial.headGauge P u v.length
    let r := Gauge.Trial.endGauge P u v.length
    ∃t k,reached p w m t h r ∧ observed p w m k b := by
  intro p w m h r
  have y : flow p w m=b::(!b)::false::(Gauge.Trial.generated v++Gauge.Trial.extra P u v) :=
    Gauge.Trial.cut P u v b
  have g : flow p w m≠[] := by rw [y];simp
  obtain ⟨a,d⟩ := Gauge.Trial.sizes P u v b
  exact ⟨_,_,(route p w m _ _ _ (fun j l => Gauge.prior _ _ _ g j (by omega))).mpr
    ⟨rfl,a.symm,d.symm⟩,(result _ _ _ _ _ y ..).mpr ⟨rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
