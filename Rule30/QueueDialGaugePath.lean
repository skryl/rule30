import Rule30.QueueDialGaugeCycle

/-! After setup, the observer keeps two widths and the rule phase. The row is always the physical orbit and the time argument indexes observations only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def path (p : CTS.Program) (x : Row) (scale : Nat) (w : Word) : Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r => boot scale w t h r
  | n+1,t,h,r =>
    ∃u d i k,path p x scale w n u i k ∧
      move i k (frame x u) (p.rules (Cursor.slot p n)) d h r ∧ t=u+d

variable (p : CTS.Program) (w : Word)

def scale := 2^Bearing.level p w
def root := Cursor.root p w
def rank (n : Nat) := Bearing.level p w+3*n
def age (n : Nat) := release (rank p w n) (flow p w n)
def front (n : Nat) := 2^rank p w n
def rear (n : Nat) := 2^(rank p w n+3*(flow p w n).length)

def reports (n : Nat) :=
  ∃t h r,path p (root p w) (scale p w) w n t h r ∧ read h (frame (root p w) t) true

theorem physical (t : Nat) :
    frame (root p w) t=frame ((Bearing.code p).row w) (1+t) := Cursor.ordinary p w t

theorem member (t : Nat) : frame (root p w) t=(unitClock p w).row t := by
  rw [physical,Gong.visit]

theorem prior (n : Nat) (live : flow p w n≠[]) (k : Nat) (l : k≤n) : flow p w k≠[] := by
  induction n generalizing k with
  | zero => rwa [show k=0 by omega]
  | succ n ih =>
    by_cases e : k=n+1
    · rwa [e]
    apply ih _ k (by omega)
    intro h
    apply live
    rw [HiddenTile.Ivy.Fifo.tick,h];rfl

theorem route (n t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    path p (root p w) (scale p w) w n t h r ↔
      t=age p w n ∧ h=front p w n ∧ r=rear p w n := by
  induction n generalizing t h r with
  | zero => rw [path,scale,loaded];rfl
  | succ n ih =>
    obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
      cases e : flow p w n with
      | nil => exact False.elim (ready n (by omega) e)
      | cons b v => exact ⟨b,v,rfl⟩
    have old := fun i (l : i<n) => ready i (by omega)
    have advance (d : Nat) :
        move (front p w n) (rear p w n) (frame (root p w) (age p w n))
          (p.rules (Cursor.slot p n)) d h r ↔
          age p w n+d=age p w (n+1) ∧ h=front p w (n+1) ∧ r=rear p w (n+1) := by
      have f : rank p w (n+1)=rank p w n+3 := by simp [rank,Nat.mul_succ,Nat.add_assoc]
      simp only [member,age,front,rear,y,f,ForwardLoom.Spur.Walker.symbols p w n b v y]
      exact moved p w (rank p w n) (Nat.le_add_right ..) n b v d h r
    rw [path]
    constructor
    · rintro ⟨u,d,i,k,g,f,a⟩
      obtain ⟨rfl,rfl,rfl⟩ := (ih _ _ _ old).mp g
      obtain ⟨l,e⟩ := (advance d).mp f
      exact ⟨a.trans l,e⟩
    rintro ⟨a,s,e⟩
    have l : age p w n<age p w (n+1) :=
      Gong.rises p (Bearing.level p w) w n (ready n (by omega))
    obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    exact ⟨_,d,_,_,(ih _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,(advance d).mpr ⟨f.symm,s,e⟩,a.trans f⟩

theorem listen (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) (c : Bool) :
    read (front p w n) (frame (root p w) (age p w n)) c ↔ c=b := by
  rw [member,front,age,e];exact decides p w _ (Nat.le_add_right ..) _ _ _

theorem correct (n : Nat) (live : flow p w n≠[]) :
    reports p w n ↔ (flow p w n).head?=some true := by
  have g := fun t h r => route p w n t h r (fun i l => prior p w n live i (by omega))
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases y : flow p w n with
    | nil => exact False.elim (live y)
    | cons b v => exact ⟨b,v,rfl⟩
  rw [e,List.head?_cons,Option.some.injEq,eq_comm,←listen p w n b v e true]
  constructor
  · rintro ⟨t,h,r,a,f⟩
    obtain ⟨rfl,rfl,rfl⟩ := (g ..).mp a
    exact f
  exact fun f => ⟨_,_,_,(g ..).mpr ⟨rfl,rfl,rfl⟩,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
