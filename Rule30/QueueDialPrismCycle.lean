import Rule30.QueueDialPrismTrain

/-! The gate uses current and arriving pulse events. No address,
width or variable count is an input to the transition. The input
word is consumed during setup. The phase selects a finite appendant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Gong (release)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def boot (feed : Feed) (w : Word) (t v : Nat) :=
  ∃s u,first feed 0 s ∧ reflect crawl 0 s u ∧ push feed s true w t ∧ sync s u t v

def step (feed : Feed) (rule : Word) (s u t v : Nat) :=
  ∃b f a,Tint.decode (feed s)=some b ∧ count s u (10-2*b.toNat) f ∧ tune b s f a ∧
    push feed f (decide (feed s=some (2,true))) (if b then rule else []) t ∧ sync f a t v

variable (p : CTS.Program) (w : Word)

theorem onset (r : Nat) : first (Tint.output p w) 0 r ↔ r=Wake.seedTime p w := by
  rw [Tint.base]
  have h : first (Tint.output p w) 0 (Tint.power p w 0) := by
    refine ⟨Nat.zero_le _,(struck ..).mpr ⟨_,rfl⟩,?_⟩
    intro u _ g z
    obtain ⟨j,rfl⟩ := (struck ..).mp z
    exact Nat.not_le.mpr g (Tint.earlier p w (Nat.zero_le j))
  exact ⟨fun g => unique _ _ _ _ g h,fun e => e.symm ▸ h⟩

theorem started (t v : Nat) :
    boot (Tint.output p w) w t v ↔ t=Gauge.age p w 0 ∧ v=t+Gauge.front p w 0 := by
  have h : Gauge.front p w 0=Gauge.scale p w := rfl
  have l : ∃k,Gauge.age p w 0=Wake.seedTime p w+Gauge.scale p w*k := by
    refine ⟨body w,?_⟩
    rw [Gauge.age,Gong.release,show flow p w 0=w from rfl,Nat.mul_add,Nat.add_comm,
      Wake.seedTime,Nat.mul_comm 2]
    rfl
  rw [h]
  constructor
  · rintro ⟨s,u,g,f,y,k⟩
    obtain rfl := (onset p w s).mp g
    obtain rfl := (crawlDelay (Gauge.scale p w) u).mp f
    obtain rfl := (loaded p w t).mp y
    exact ⟨rfl,(resumed _ _ _ _ l).mp k⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,(onset ..).mpr rfl,(crawlDelay ..).mpr rfl,(loaded ..).mpr rfl,
    (resumed _ _ _ _ l).mpr rfl⟩

theorem added (n : Nat) (b : Bool) (x : Word) (q : flow p w n=b::x) (t : Nat) :
    let j := Gauge.rank p w n+3
    let z := p.rules (Cursor.slot p n)
    let c := Tint.output p w (Gauge.age p w n)
    push (Tint.output p w) (release j x) (decide (c=some (2,true)))
      (if b then z else []) t ↔ t=Gauge.age p w (n+1) := by
  intro j z c
  have a : Gauge.rank p w (n+1)=j := by unfold j Gauge.rank;omega
  rw [Gauge.age,a,ForwardLoom.Spur.Walker.symbols p w n b x q,production,←Cursor.position]
  cases b
  · simp [push]
  have y : decide (c=some (2,true))=decide (x=[]) := by
    unfold c;rw [Tint.high p w n x q];simp
  rw [y,if_pos rfl]
  exact extended p w j (by unfold j Gauge.rank;omega) x z t

theorem pulses (j : Nat) (x z : Word) :
    ∃k,release j (x++z)=release j x+2^j*k := by
  refine ⟨2^(3*x.length)*body z,?_⟩
  rw [release,release,Queue.append,Nat.add_right_comm (body x),Nat.mul_add (2^j) (body x+2)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
