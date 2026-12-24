import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixBoundary

/-!
Exhaust the four input ticks between two synchronized low boundaries.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Pattern (m a b c d u v w y : Bool) :=
  if m then
    u=false ∧ v=(!a) ∧ w=a ∧ y=(!a) ∧ b=(!a) ∧ c=a ∧ d=a
  else
    (u=false ∧ v=(!a) ∧ b=a) ∧ (w=false ∧ y=(!c) ∧ d=c)

def Packet (x : Arm) (m : Bool) (t : Nat) :=
  Pattern m (x.a t) (x.a (t+1)) (x.a (t+2)) (x.a (t+3))
    (x.b t) (x.b (t+1)) (x.b (t+2)) (x.b (t+3))

theorem check (a b c d m : Bool) :
    let v := !a
    let z := !(b || v)
    let y := !(c || z)
    let z' := !((!b) || a)
    let y' := !((!c) || z')
    (z ^^ z')=m → (!(d || y))=false → (!((!d) || y'))=false →
    Pattern m a b c d false v z y := by
  revert a b c d m
  unfold Pattern
  decide +kernel

variable {x : Arm} {t p : Nat}

theorem packet (r : Runs x) (h : Nor.Anti x.a 0 p)
    (g : Nor.Anchor x.b p t) (f : Nor.Anchor x.b p (t+4)) :
    Packet x (delta x p (t+2)) t := by
  have q (s : Nat) : x.b (s+1)=(!(x.a s || x.b s)) := r.1 s (by omega)
  have a := f.1
  have b := f.2
  rw [show t+4+p=t+p+4 by omega,q (t+p+3),q (t+p+2),q (t+p+1),q (t+p),g.2,
    show t+p+3=t+3+p by omega,show t+p+2=t+2+p by omega,show t+p+1=t+1+p by omega,
    h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),
    Bool.or_false,Bool.not_not] at b
  rw [q (t+3),q (t+2),q (t+1),q t,g.1,Bool.or_false] at a
  unfold Packet delta
  rw [show t+2+p=t+p+2 by omega,q (t+p+1),q (t+p),g.2,
    show t+p+1=t+1+p by omega,h _ (by omega),h _ (by omega),Bool.or_false,Bool.not_not,
    q (t+2),q (t+1),q t,g.1,Bool.or_false]
  exact check _ _ _ _ _ rfl a b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
