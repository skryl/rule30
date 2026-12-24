import Rule30.QueueDialTintRead

/-! External gating at a stationary endpoint. One unit of the
logical schedule is two ordinary ticks at this endpoint. The input
is consumed by the initial timing pass. All later decisions use
incoming labels on the dates reached by the preceding decisions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def command (feed : Nat → Option Packet) (s h r : Nat) (rule : Word) (d h' r' : Nat) :=
  ∃b u v,decode (feed s)=some b ∧ Gauge.laps h (10-2*b.toNat) u ∧
    Gauge.push r (if b then rule else []) v r' ∧ d=u+v ∧ h'=Gauge.grow h

def path (p : CTS.Program) (w : Word) (feed : Nat → Option Packet) :
    Nat → Nat → Nat → Nat → Prop
  | 0,s,h,r => Gauge.boot (Gauge.scale p w) w s h r
  | n+1,s,h,r =>
    ∃u a b d,path p w feed n u a b ∧
      command feed u a b (p.rules (Cursor.slot p n)) d h r ∧ s=u+d

def alarm (p : CTS.Program) (w : Word) (feed : Nat → Option Packet) :=
  ∃n s h r,path p w feed n s h r ∧ feed s=some (0,true)

variable (p : CTS.Program) (w : Word)

theorem same (n : Nat) (v : Word) (b : Bool) (e : flow p w n=b::v)
    (rule : Word) (d h r : Nat) :
    command (output p w) (Gauge.age p w n) (Gauge.front p w n) (Gauge.rear p w n)
      rule d h r ↔
    Gauge.move (Gauge.front p w n) (Gauge.rear p w n)
      (Ruler.frame (Gauge.root p w) (Gauge.age p w n)) rule d h r := by
  have f : Gauge.front p w n≠Gauge.rear p w n :=
    (Gauge.distinct _ _).mpr (by rw [e];simp)
  simp only [command,Gauge.move,read,e,List.head?_cons,Option.some.injEq,Gauge.measured,
    Gauge.chosen,Gauge.listen p w n _ _ e,and_iff_right f,eq_comm (a:=b),and_assoc]

theorem route (n s h r : Nat) :
    path p w (output p w) n s h r ↔
      (∀i<n,flow p w i≠[]) ∧ s=Gauge.age p w n ∧ h=Gauge.front p w n ∧
        r=Gauge.rear p w n := by
  induction n generalizing s h r with
  | zero =>
    rw [path,Gauge.scale,Gauge.loaded]
    simp [Gauge.age,Gauge.front,Gauge.rear,Gauge.rank,show flow p w 0=w from rfl]
  | succ n ih =>
    constructor
    · rintro ⟨u,a,b,d,h₁,h₂,g⟩
      obtain ⟨old,rfl,rfl,rfl⟩ := (ih _ _ _).mp h₁
      have live : flow p w n≠[] := by
        obtain ⟨x,_,_,f,_⟩ := h₂
        rw [read] at f
        intro e;rw [e] at f;contradiction
      obtain ⟨c,v,e⟩ : ∃c v,flow p w n=c::v := by
        cases y : flow p w n with
        | nil => contradiction
        | cons c v => exact ⟨c,v,rfl⟩
      have f := fun i (k : i<n+1) => Gauge.prior p w n live i (by omega)
      exact ⟨f,(Gauge.route p w (n+1) s h r f).mp ⟨_,d,_,_,
        (Gauge.route p w n _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,
        (same p w n v c e _ _ _ _).mp h₂,g⟩⟩
    rintro ⟨a,rfl,rfl,rfl⟩
    have live := a n (by omega)
    obtain ⟨c,v,e⟩ : ∃c v,flow p w n=c::v := by
      cases y : flow p w n with
      | nil => contradiction
      | cons c v => exact ⟨c,v,rfl⟩
    have f := (Gauge.route p w (n+1) _ _ _ a).mpr ⟨rfl,rfl,rfl⟩
    obtain ⟨u,d,i,j,t,h₂,g⟩ := f
    have old := fun i (k : i<n) => a i (by omega)
    obtain ⟨rfl,rfl,rfl⟩ := (Gauge.route p w n _ _ _ old).mp t
    exact ⟨_,_,_,d,(ih _ _ _).mpr ⟨old,rfl,rfl,rfl⟩,
      (same p w n v c e _ _ _ _).mpr h₂,g⟩

theorem complete : alarm p w (output p w) ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨n,s,h,r,q,g⟩
    obtain ⟨_,rfl,_,_⟩ := (route p w _ _ _ _).mp q
    exact ⟨n,(red p w n).mp g⟩
  intro e
  obtain ⟨n,t,h,z,g⟩ := (Chase.exhausted p w).mpr e
  obtain ⟨q,_,a,b,_⟩ := (Chase.route p w n _ _ _ _).mp g
  have f : flow p w n=[] := Classical.byContradiction fun k =>
    (Gauge.distinct (Gauge.rank p w n) (flow p w n)).mpr k (a.symm.trans b)
  exact ⟨n,_,_,_,(route p w n _ _ _).mpr ⟨q,rfl,rfl,rfl⟩,(red p w n).mpr f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
