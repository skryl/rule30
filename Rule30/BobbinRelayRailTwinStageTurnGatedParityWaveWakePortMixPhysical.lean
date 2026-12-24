import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixOften

/-!
All eleven streams are literal Rule 30 lanes beside a toggling tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def cells (x : Row) (o d : Int) (t : Nat) : Nine :=
  ⟨rail x o t (d+4),
   rail x o t (d+5),
   rail x o t (d+6),
   rail x o t (d+7),
   rail x o t (d+8),
   rail x o t (d+9),
   rail x o t (d+10),
   rail x o t (d+11),
   rail x o t (d+12)⟩

def observe (x : Row) (o d : Int) (t p : Nat) : Arm :=
  ⟨fun k => rail x o (Nor.prime t p+k) (d+2),
   fun k => rail x o (Nor.prime t p+k) (d+3),
   fun k => cells x o d (Nor.prime t p+k)⟩

theorem tickAt (x : Row) (o d : Int) (t : Nat) (i : Int) :
    rail x o (t+1) (d+(i+2))=
      (rail x o t (d+i) ^^ (rail x o t (d+(i+1)) || rail x o t (d+(i+2)))) := by
  rw [←Int.add_assoc,tick,Int.add_assoc d i 1]

theorem future (x : Row) (o d : Int) (t : Nat) :
    cells x o d (t+1)=advance (cells x o d t) (rail x o t (d+2)) (rail x o t (d+3)) := by
  unfold cells
  have a2 := tickAt x o d t 2
  rw [show (2+2:Int)=4 by decide,show (2+1:Int)=3 by decide] at a2
  have a3 := tickAt x o d t 3
  rw [show (3+2:Int)=5 by decide,show (3+1:Int)=4 by decide] at a3
  have a4 := tickAt x o d t 4
  rw [show (4+2:Int)=6 by decide,show (4+1:Int)=5 by decide] at a4
  have a5 := tickAt x o d t 5
  rw [show (5+2:Int)=7 by decide,show (5+1:Int)=6 by decide] at a5
  have a6 := tickAt x o d t 6
  rw [show (6+2:Int)=8 by decide,show (6+1:Int)=7 by decide] at a6
  have a7 := tickAt x o d t 7
  rw [show (7+2:Int)=9 by decide,show (7+1:Int)=8 by decide] at a7
  have a8 := tickAt x o d t 8
  rw [show (8+2:Int)=10 by decide,show (8+1:Int)=9 by decide] at a8
  have a9 := tickAt x o d t 9
  rw [show (9+2:Int)=11 by decide,show (9+1:Int)=10 by decide] at a9
  have a10 := tickAt x o d t 10
  rw [show (10+2:Int)=12 by decide,show (10+1:Int)=11 by decide] at a10
  rw [a2,a3,a4,a5,a6,a7,a8,a9,a10]
  rfl

variable {x : Row} {o d : Int} {t p : Nat}

theorem valid (h : Toggle x o d t p) :
    Runs (observe x o d t p) ∧ Nor.Anti (observe x o d t p).a 0 p := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k _
    dsimp only [observe]
    rw [←Nat.add_assoc]
    exact Nor.reset h _ (by omega)
  · intro k
    dsimp only [observe]
    rw [←Nat.add_assoc]
    exact future _ _ _ _
  intro k _
  dsimp only [observe]
  rw [←Nat.add_assoc]
  exact Nor.mirror h _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
