import Rule30.QueueDialDawnCycle

/-! All live commands use the same binary channel, two gauge widths and a rotating rule. The shift models independent probe delays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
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

def path (a : Shift) (p : CTS.Program) (x : Nat → Bool) (z scale : Nat) (v : Word) :
    Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r => boot z scale v t h r
  | n+1,t,h,r =>
    ∃u i k,path a p x z scale v n u i k ∧ move a x n u i k (p.rules (Cursor.slot p n)) t h r

variable (a : Shift) (p : CTS.Program) (w : Word) (n : Nat)

def reached := path a p (trace p w) (pad p w) (scale w) w n
def observed (k : Nat) (b : Bool) :=
  ∃t h r,reached a p w n t h r ∧ h≠r ∧ choice a (trace p w) n t h k b

variable (g : mask w=false)
include g
theorem route (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    reached a p w n t h r ↔ t=pulse p w n ∧ h=front w n ∧ r=rear p w n := by
  unfold reached
  induction n generalizing t h r with
  | zero => rw [path,setup p w g]
  | succ n ih =>
    have old := fun i (l : i<n) => ready i (by omega)
    rw [path,←advanced p w n g (ready n (by omega))]
    constructor
    · rintro ⟨u,i,k,q,f⟩
      obtain ⟨u',i',k'⟩ := (ih _ _ _ old).mp q
      rwa [u',i',k'] at f
    exact fun f => ⟨_,_,_,(ih _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f⟩

theorem result (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    observed a p w n k c ↔ k=count w n ∧ c=b := by
  have live : flow p w n≠[] := by rw [y];simp
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have f : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  rw [←picked p w n b v g y a]
  constructor
  · rintro ⟨t,h,r,u,_,e⟩
    obtain ⟨x,z,_⟩ := (route a p w _ g _ _ _ old).mp u
    rwa [x,z] at e
  exact fun e => ⟨_,_,_,(route a p w _ g _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f,e⟩

theorem heard (l : flow p w n≠[]) :
    (∃k,observed a p w n k true) ↔ (flow p w n).head?=some true := by
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases y : flow p w n with
    | nil => exact False.elim (l y)
    | cons b v => exact ⟨b,v,rfl⟩
  simp [result a p w n g b v e,e,eq_comm]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
