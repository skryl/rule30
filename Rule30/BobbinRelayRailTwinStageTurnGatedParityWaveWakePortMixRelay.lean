import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixPhysical

/-!
The live bit and its complement control the actual mirror streams for all later time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The last tap continues in the selected reference phase, or
its exact complement if the arithmetic bit entered inverted. -/
def Tracks (y x : Row) (z o d : Int) (t s : Nat) (b : Bool) :=
  ∀k,rail y z (t+k) d=(rail x o (s+k) d ^^ b)

variable {x y : Row} {o z d : Int} {s t p : Nat} {b : Bool}

theorem follows (h : Toggle x o d s p) (g : Agrees y x z o t s (d-1))
    (v : rail y z t d=(rail x o s d ^^ b)) : Tracks y x z o d t s b := by
  intro k
  induction k with
  | zero => exact v
  | succ k ih =>
    have w := stays g k
    have u := (h (s+k) (by omega)).2
    have a := Write.actual ((w (d-1) (by omega)).trans u)
    rw [←Nat.add_assoc,←Nat.add_assoc,a.2.2.2,(Write.actual u).2.2.2,
      w (d-2) (by omega),ih,Bool.xor_assoc]

theorem toggled (h : Toggle x o d s p) (g : Agrees y x z o t s (d-1))
    (v : Tracks y x z o d t s b) : Toggle y z d t p := by
  intro r l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have q := h (s+k) (by omega)
  refine ⟨?_,(stays g k _ (by omega)).trans q.2⟩
  rw [Nat.add_assoc,v,v,←Nat.add_assoc,q.1]
  cases rail x o (s+k) d <;> cases b <;> rfl

theorem sensor (h : Toggle x o d s p) (g : Toggle y z d t p)
    (v : Tracks y x z o d t s b) (k : Nat) :
    (observe y z d t p).a k=((observe x o d s p).a k ^^ b) := by
  dsimp only [observe,Nor.prime]
  rw [show t+p+2+k=t+(p+1+k)+1 by omega,
    show s+p+2+k=s+(p+1+k)+1 by omega,
    Write.Face.copied g (by omega),Write.Face.copied h (by omega),v]
  cases rail _ _ _ _ <;> cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
