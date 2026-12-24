import Rule30.QueueDialPrismMove

/-! An exact scheduled alarm for the fixed five-appendant source.
All travelling delay markers and packet relays are external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

def path (feed : Feed) : Nat → Nat → Nat → Prop
  | 0,t,v => boot feed w t v
  | n+1,t,v => ∃s u,path feed n s u ∧ step feed (p.rules (Cursor.slot p n)) s u t v

def alarm (feed : Feed) := ∃n t v,path p w feed n t v ∧ feed t=some (0,true)

theorem route (n t v : Nat) :
    path p w (Tint.output p w) n t v ↔
      (∀i<n,flow p w i≠[]) ∧ t=Gauge.age p w n ∧ v=t+Gauge.front p w n := by
  induction n generalizing t v with
  | zero => simp [path,started]
  | succ n ih =>
    constructor
    · rintro ⟨s,u,y,g⟩
      obtain ⟨_,rfl,rfl⟩ := (ih s u).mp y
      have live : flow p w n≠[] := by
        obtain ⟨b,_,_,f,_⟩ := g
        rw [Tint.read] at f
        intro e;rw [e] at f;contradiction
      obtain ⟨b,x,q⟩ : ∃b x,flow p w n=b::x := by
        cases e : flow p w n with
        | nil => contradiction
        | cons b x => exact ⟨b,x,rfl⟩
      exact ⟨fun i k => Gauge.prior p w n live i (by omega),(moved p w n b x q t v).mp g⟩
    rintro ⟨l,g⟩
    obtain ⟨b,x,q⟩ : ∃b x,flow p w n=b::x := by
      cases e : flow p w n with
      | nil => exact False.elim (l n (by omega) e)
      | cons b x => exact ⟨b,x,rfl⟩
    exact ⟨_,_,(ih _ _).mpr ⟨fun i k => l i (by omega),rfl,rfl⟩,
      (moved p w n b x q t v).mpr g⟩

theorem complete :
    alarm p w (Tint.output p w) ↔ ∃n,flow p w n=[] := by
  rw [←Tint.complete]
  constructor
  · rintro ⟨n,t,v,g,a⟩
    obtain ⟨l,rfl,_⟩ := (route ..).mp g
    exact ⟨n,_,_,_,(Tint.route ..).mpr ⟨l,rfl,rfl,rfl⟩,a⟩
  rintro ⟨n,t,h,r,g,a⟩
  obtain ⟨l,rfl,_⟩ := (Tint.route ..).mp g
  exact ⟨n,_,_,(route ..).mpr ⟨l,rfl,rfl⟩,a⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Penta.CM.input p s
    alarm Penta.Fixed.source w (Tint.output Penta.Fixed.source w) ↔ Two.CM.Terminates p s :=
  (complete ..).trans (Penta.CM.terminates p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
