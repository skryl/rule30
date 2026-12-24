import Rule30.QueueDialFreshTimer

/-! The queue may attempt to continue unconditionally. On a live command the pulse-driven transition agrees with the timed observer, even though it never inspects a rear deadline. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

def read (s m : Nat) (old : Option Bool) (c : Bool) (j d : Nat) :=
  ∃u v t,Wake.wait p w m s (Wake.factor old*2) u ∧
    Wake.encounter p w (s+u) (m/2) j ∧
    Wake.wait p w m (s+u) (Wake.factor old*2) v ∧
    c=(!Wake.localBit p w (s+u+v) j) ∧
    Wake.wait p w m (s+u+v) (Wake.factor old*(if c then 0 else 1)) t ∧ d=u+v+t

def step (s m : Nat) (old : Option Bool) (r : Nat) (rule : Word)
    (d j : Nat) (c : Bool) (r' : Nat) :=
  ∃u v,read p w s m old c j u ∧ Gauge.push r (if c then rule else []) v r' ∧ d=u+v

theorem live (n : Nat) (e : flow p w n≠[]) (rule : Word)
    (d m : Nat) (c : Bool) (r : Nat) :
    step p w (Gauge.age p w n) (Wake.mark p w n) (Wake.last p w n) (Gauge.rear p w n)
        rule d m c r ↔
      Wake.step p w (Gauge.age p w n) (Wake.mark p w n) (Wake.last p w n) (Gauge.rear p w n)
        rule d m c r := by
  have f (u : Nat) := Wake.stroke p w n 0 2 u
  simp only [Nat.mul_zero,Nat.add_zero] at f
  simp only [step,Wake.step,read,Wake.pop,Wake.allowed,f,and_iff_right e,show 2*2=4 from rfl]

/-- The drive has no alarm input. Only appending uses a rear width. -/
def path : Nat → Nat → Nat → Nat → Option Bool → Prop
  | 0,s,m,r,old =>
    Gauge.boot (Gauge.scale p w) w s (Gauge.scale p w) r ∧
    Wake.encounter p w (Gauge.scale p w) 0 m ∧ old=none
  | n+1,s,m,r,old =>
    ∃a i j u d c,path n a i j u ∧
      step p w a i u j (p.rules (Cursor.slot p n)) d m c r ∧
      old=some c ∧ s=a+d

theorem together (n s m r : Nat) (old : Option Bool) (e : ∀i<n,flow p w i≠[]) :
    path p w n s m r old ↔ Wake.path p w n s m r old := by
  induction n generalizing s m r old with
  | zero => rfl
  | succ n ih =>
    have q (a i j u) := ih a i j u (fun k l => e k (by omega))
    constructor
    · rintro ⟨a,i,j,u,d,c,g,h,f,l⟩
      have z := (q _ _ _ _).mp g
      obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (Wake.route p w n _ _ _ _).mp z
      exact ⟨_,_,_,_,d,c,z,(live p w n (e n (by omega)) _ _ _ _ _).mp h,f,l⟩
    rintro ⟨a,i,j,u,d,c,g,h,f,l⟩
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (Wake.route p w n _ _ _ _).mp g
    exact ⟨_,_,_,_,d,c,(q _ _ _ _).mpr g,
      (live p w n (e n (by omega)) _ _ _ _ _).mpr h,f,l⟩

theorem route (n s m r : Nat) (old : Option Bool) (e : ∀i<n,flow p w i≠[]) :
    path p w n s m r old ↔
      s=Gauge.age p w n ∧ m=Wake.mark p w n ∧ r=Gauge.rear p w n ∧ old=Wake.last p w n := by
  rw [together p w n _ _ _ _ e,Wake.route,and_iff_right e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
