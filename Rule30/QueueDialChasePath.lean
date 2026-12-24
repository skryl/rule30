import Rule30.QueueDialChaseCycle

/-! The command relation starts the probe at moving coordinate -1
and carries its stopping pair to the next command. The same widths
and dates as Gauge hold on every prefix, up to and including an
empty launch if one occurs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
open Gauge (root scale rear age)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def path (p : CTS.Program) (x : Row) (unit : Nat) (w : Word) :
    Nat → Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r,z => Gauge.boot unit w t h r ∧ z=0
  | n+1,t,h,r,z =>
    ∃u d i k s,path p x unit w n u i k s ∧
      move i k s (frame x u) (p.rules (Cursor.slot p n)) d h r z ∧ t=u+d

variable (p : CTS.Program) (w : Word)

abbrev entry := path p (root p w) (scale p w) w

theorem route (n t h r z : Nat) :
    entry p w n t h r z ↔
      (∀i<n,flow p w i≠[]) ∧ t=age p w n ∧ h=Gauge.front p w n ∧ r=rear p w n ∧ z=base p w n := by
  unfold entry
  induction n generalizing t h r z with
  | zero =>
    rw [path,scale,Gauge.loaded]
    simp [age,Gauge.front,rear,Gauge.rank,base,and_assoc,show flow p w 0=w from rfl]
  | succ n ih =>
    rw [path]
    constructor
    · rintro ⟨u,d,i,k,s,a,m,l⟩
      obtain ⟨old,rfl,rfl,rfl,rfl⟩ := (ih _ _ _ _).mp a
      have f : flow p w n≠[] := (Gauge.distinct _ _).mp m.1
      have g := fun j (e : j<n+1) => Gauge.prior p w n f j (by omega)
      obtain ⟨b,y⟩ := (sameMove p w n f _ _ _ _ _).mp m
      have u' := (Gauge.route p w n _ _ _ old).mpr ⟨rfl,rfl,rfl⟩
      have q := (Gauge.route p w (n+1) t h r g).mp ⟨_,_,_,_,u',b,l⟩
      exact ⟨g,q.1,q.2.1,q.2.2,y⟩
    rintro ⟨ready,rfl,rfl,rfl,rfl⟩
    have old := fun i (e : i<n) => ready i (by omega)
    have a := (Gauge.route p w (n+1) _ _ _ ready).mpr ⟨rfl,rfl,rfl⟩
    rw [Gauge.path] at a
    obtain ⟨u,d,i,k,y,b,l⟩ := a
    obtain ⟨rfl,rfl,rfl⟩ := (Gauge.route p w n _ _ _ old).mp y
    exact ⟨_,d,_,_,_,(ih _ _ _ _).mpr ⟨old,rfl,rfl,rfl,rfl⟩,
      (sameMove p w n (ready n (by omega)) _ _ _ _ _).mpr ⟨b,rfl⟩,l⟩

/-- A measurement on the actual seed, starting from this command's
inherited position. The selected pair becomes the next start. -/
theorem observed (n t h r z : Nat) (e : entry p w n t h r z)
    (alive : h≠r) (c : Bool) (next : Nat) :
    let x := (Bearing.code p).row w
    read h z (frame x (1+t)) c next ↔
      (flow p w n).head?=some c ∧ next=base p w (n+1) := by
  intro x
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (route p w n t h r z).mp e
  have g : flow p w n≠[] := (Gauge.distinct _ _).mp alive
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases u : flow p w n with
    | nil => contradiction
    | cons b v => exact ⟨b,v,rfl⟩
  unfold x
  rw [←Gauge.physical]
  rw [listen p w n b v y,y,List.head?_cons,Option.some.injEq,eq_comm]

def empty := ∃n t h z,entry p w n t h h z

theorem exhausted : empty p w ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨n,t,h,z,g⟩
    obtain ⟨_,_,a,b,_⟩ := (route p w n _ _ _ _).mp g
    exact ⟨n,Classical.byContradiction fun f => (Gauge.distinct (Gauge.rank p w n) (flow p w n)).mpr f (a.symm.trans b)⟩
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : ∃i,i<n ∧ flow p w i=[]
    · obtain ⟨i,e,b⟩ := u
      exact ih i e b
    have old := fun i (l : i<n) => show flow p w i≠[] from fun g => u ⟨i,l,g⟩
    have f : Gauge.front p w n=rear p w n := by simp [Gauge.front,rear,h]
    exact ⟨n,_,_,_,(route p w n _ _ _ _).mpr ⟨old,rfl,rfl,f,rfl⟩⟩

def reports (n : Nat) :=
  ∃t h r z next,entry p w n t h r z ∧ h≠r ∧
    read h z (frame (root p w) t) true next

theorem correct (n : Nat) : reports p w n ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨t,h,r,z,next,e,g,l⟩
    have u := (observed p w n _ _ _ _ e g true next)
    rw [Gauge.physical] at l
    exact (u.mp l).1
  intro e
  obtain ⟨v,y⟩ : ∃v,flow p w n=true::v := by
    cases u : flow p w n with
    | nil => simp [u] at e
    | cons b v => simp [u] at e;exact ⟨v,by rw [e]⟩
  have g : flow p w n≠[] := by rw [y];simp
  have old := fun i (l : i<n) => Gauge.prior p w n g i (by omega)
  exact ⟨_,_,_,_,_,(route p w n _ _ _ _).mpr ⟨old,rfl,rfl,rfl,rfl⟩,
    (Gauge.distinct _ _).mpr g,(listen p w n _ _ y _ _).mpr ⟨rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
