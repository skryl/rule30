import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortPhase

/-!
A program-only western half-line meets the computed bit at the next site.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A half-line copied in coordinates moving one site west per tick. -/
def Agrees (x y : Row) (o z : Int) (s t : Nat) (d : Int) :=
  ∀a : Int,a≤d → rail x o s a=rail y z t a

def receiver (x : Row) (o : Int) (s D : Nat) : Tape :=
  fun q => rail x o s (↑D-↑q)

def matchAt (x : Row) (o : Int) (s D N i j : Nat) (c : Bool) (r : Nat) :=
  load N i j c D r (receiver x o s D)

variable {x y : Row} {o z d : Int} {N i j s t : Nat}

theorem stays (h : Agrees x y o z s t d) (m : Nat) :
    Agrees x y o z (s+m) (t+m) d := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a u
    rw [←Nat.add_assoc,←Nat.add_assoc,show a=a-2+2 by omega,tick,tick,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem attach {D r M : Nat} (u : skip r+t=M) (w : west y z M=receiver x o s D) :
    Agrees (align y D r) x z o t s D := by
  intro a b
  refine (translated y z D r a u).trans ?_
  have e := congrFun w (↑D-a).toNat
  rw [west,receiver,show -↑(↑D-a).toNat=a-↑D by omega,
    show ↑D-↑(↑D-a).toNat=a by omega] at e
  exact e

theorem feed {r M : Nat} (y : Row) (z : Int) (D : Nat) (u : skip r+t=M) :
    rail (align y D r) z t (↑D+1)=rail y z M 1 := by
  rw [translated _ _ _ _ _ u,show ↑D+1-↑D=(1:Int) by omega]

theorem entry (u : i≤N) (v : j≤N) (h : Rear.cost j≤i)
    (x : Row) (o : Int) (s D : Nat) (c : Bool) (r : Nat) :
    let y := matchAt x o s D N i j c r
    Agrees y x (origin N) o (date N r) s D ∧
    rail y (origin N) (date N r) (↑D+1)=pulse i j := by
  exact ⟨attach (length N r) (begins u v h c (receiver x o s D)),
    (feed (seed N i j c (receiver x o s D)) (origin N) D (length N r)).trans
      (firing u v h c (receiver x o s D))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
