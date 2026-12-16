import Rule30.QueueDialCoastCycle

/-! The moving observer obtains the next interval and ray from its own two observations. The continuous-time trajectory is verified separately. -/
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
def path (p : CTS.Program) (x : Row) (scale : Nat) (w : Word) :
    Nat → Nat → Nat → Nat → Int → Prop
  | 0,t,h,r,i => boot scale w t h r i
  | n+1,t,h,r,i =>
    ∃u d g f a,path p x scale w n u g f a ∧
      move g f a (frame x u) (p.rules (Cursor.slot p n)) d h r i ∧ t=u+d

variable (p : CTS.Program) (w : Word)

def reports (n : Nat) :=
  ∃t h r i k,path p (root p w) (Gauge.scale p w) w n t h r i ∧
    test (frame (root p w) t) i h k true

theorem gap (n : Nat) (live : flow p w n≠[]) :
    age p w n+extra (H p w n)<age p w (n+1) := by
  have l : Gauge.age p w n<Gauge.age p w (n+1) := Gong.rises p (Bearing.level p w) w n live
  rw [age,age,Nat.add_assoc,add];omega

theorem route (n t h r : Nat) (i : Int) (ready : ∀j<n,flow p w j≠[]) :
    path p (root p w) (Gauge.scale p w) w n t h r i ↔
      t=age p w n ∧ h=H p w n ∧ r=W p w n ∧ i=entry p w n := by
  induction n generalizing t h r i with
  | zero => rw [path,setup]
  | succ n ih =>
    have g := fun j (l : j<n) => ready j (by omega)
    have live := ready n (by omega)
    rw [path]
    constructor
    · rintro ⟨u,d,m,s,a,y,f,b⟩
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (ih _ _ _ _ g).mp y
      obtain ⟨l,e⟩ := (advanced p w n live ..).mp f
      exact ⟨b.trans l,e⟩
    rintro ⟨e,rfl,rfl,rfl⟩
    have l := gap p w n live
    obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show age p w n≤age p w (n+1) by omega)
    exact ⟨_,d,_,_,_,(ih _ _ _ _ g).mpr ⟨rfl,rfl,rfl,rfl⟩,
      (advanced p w n live ..).mpr ⟨f.symm,rfl,rfl,rfl⟩,e.trans f⟩

theorem sound (n : Nat) (live : flow p w n≠[]) :
    reports p w n ↔ (flow p w n).head?=some true := by
  have old := fun j (l : j<n) => Gauge.prior p w n live j (by omega)
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  rw [y,List.head?_cons,Option.some.injEq,eq_comm]
  constructor
  · rintro ⟨t,h,r,i,k,z,g⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (route p w _ _ _ _ _ old).mp z
    exact ((found p w n b v y ..).mp g).2
  exact fun g => ⟨_,_,_,_,_,(route p w _ _ _ _ _ old).mpr ⟨rfl,rfl,rfl,rfl⟩,
    (found p w n b v y ..).mpr ⟨rfl,g⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
