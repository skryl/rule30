import Rule30.QueueDialPrismCycle

/-! Every live command reaches a unique next appointment. The first
pulse at that appointment has the new front spacing even if no
symbols are appended or appending takes arbitrarily long. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Gong (release)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

theorem moved (n : Nat) (b : Bool) (x : Word) (q : flow p w n=b::x) (t v : Nat) :
    let s := Gauge.age p w n
    step (Tint.output p w) (p.rules (Cursor.slot p n)) s (s+Gauge.front p w n) t v ↔
      t=Gauge.age p w (n+1) ∧ v=t+Gauge.front p w (n+1) := by
  intro s
  let j := Gauge.rank p w n+3
  let f := release j x
  let h := Gauge.front p w n
  have a : Gauge.rank p w (n+1)=j := by unfold j Gauge.rank;omega
  have g : Gauge.front p w (n+1)=h*8 := by
    rw [Gauge.front,a];unfold j;rw [Nat.pow_add _ _ 3];rfl
  have gap : f=s+h*(10-2*b.toNat) := by
    unfold s Gauge.age
    rw [q];exact (Gauge.gap ..).symm
  have next : ∃k,Gauge.age p w (n+1)=f+(h*8)*k := by
    rw [Gauge.age,ForwardLoom.Spur.Walker.symbols p w n b x q,←g,Gauge.front,a]
    exact pulses ..
  have read : Tint.decode (Tint.output p w s)=some b := by
    unfold s;rw [Tint.read,q];rfl
  rw [g]
  constructor
  · rintro ⟨c,d,u,y,z,k,l,m⟩
    obtain rfl := Option.some.inj (y.symm.trans read)
    have e : d=f := ((selected ..).mp z).trans gap.symm
    subst d
    obtain rfl := (tuned _ _ _ _ _ gap).mp k
    obtain rfl := (added p w n _ x q _).mp l
    exact ⟨rfl,(resumed _ _ _ _ next).mp m⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨b,f,_,read,(selected ..).mpr gap,(tuned _ _ _ _ _ gap).mpr rfl,
    (added p w n b x q _).mpr rfl,(resumed _ _ _ _ next).mpr rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
