import Rule30.QueueDialMirrorCycle

/-! A stream of literal samples supplies every branch and restores the mask each time. The phase contains the masked binary queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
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
def path (p : CTS.Program) (x : Nat → Bool) (z scale : Nat) (w : Word) : Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r => boot z scale w t h r
  | n+1,t,h,r =>
    ∃u i k,path p x z scale w n u i k ∧ move x u i k (p.rules (Cursor.slot p n)) t h r

variable (p : CTS.Program) (w : Word) (n : Nat)
def reached := path p (stream p w) (pad p w) (scale w) (hide (mask w) w) n

def observed (k : Nat) (b : Bool) :=
  ∃t h r,reached p w n t h r ∧ h≠r ∧ test (stream p w) t h k b

theorem route (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    reached p w n t h r ↔ t=stamp p w n ∧ h=front w n ∧ r=rear p w n := by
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

theorem residual (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) (g : reached p w n t h r) :
    t-B (Penta.Path.lag t)=age p w n := by
  obtain ⟨rfl,_,_⟩ := (route p w n _ _ _ ready).mp g
  rw [stamp,blockIndex p w n _ (deep ..)]
  exact exposed ..

theorem result (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    observed p w n k c ↔ k=skips w n ∧ c=b := by
  have live : flow p w n≠[] := by rw [y];simp
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have g : front w n ≠ rear p w n := (Gauge.distinct ..).mpr live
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

theorem pair (p : CTS.Program) (w : Word) (n : Nat) (b : Bool) (v : Word)
    (y : flow p w n=b::v) :
    let t := next (stamp p w n) (skips w n)
    let h := front w n
    let x := stream p w
    let ref := sky (-↑(Penta.Path.lag t))
    (early x t h==ref)=b ∧ (late x t h==ref)=(!b) := by
  intro t h x ref
  have a : (early x t h==ref)=b := identified p w n b v y
  have g : early x t h≠late x t h := by unfold t;rw [arrived];exact crossed p w n
  refine ⟨a,?_⟩
  rw [←a,Bool.eq_not_of_ne g.symm]
  cases early x t h <;> cases ref <;> rfl


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
