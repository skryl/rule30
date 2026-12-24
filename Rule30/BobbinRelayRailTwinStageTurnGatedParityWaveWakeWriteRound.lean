import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteGate

/-!
Four stroboscopic visits cover the four possible operand pairs of the same physical gate. The preceding tap changes exactly with the gate control on these visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Trial (x : Row) (o i d : Int) (t : Nat) (u a b : Bool) :=
  rail x o t i=u ∧ Gate x o d t a b

def Round (x : Row) (o i d : Int) (t p : Nat) :=
  ∃u a b, Trial x o i d t u a b ∧
    Trial x o i d (t+p) (!u) (!a) b ∧
    Trial x o i d (t+2*p) u a (!b) ∧
    Trial x o i d (t+3*p) (!u) (!a) (!b)

variable {x : Row} {o i d : Int} {t T U p : Nat}

theorem round (l : Toggle x o i T p) (r : Toggle x o d U (2*p))
    (a : T≤t) (b : U≤t) :
    ∃s,t≤s ∧ s<t+2*p ∧ Round x o i d s p := by
  obtain ⟨s,w,k,y,z,e,f⟩ := controlled r b
  have m := reverse e r (by omega)
  have n := reverse f r (by omega)
  have u := (l s (by omega)).1
  have v := restored l s (by omega)
  have q := restored l (s+p) (by omega)
  rw [u,show s+p+2*p=s+3*p by omega] at q
  rw [show s+p+2*p=s+3*p by omega] at n
  exact ⟨s,w,k,_,_,_,⟨rfl,e⟩,⟨u,f⟩,⟨v,m⟩,⟨q,n⟩⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
