import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixOutput

/-!
At contact the entire region producing the eventual answer is still independent of the loaded word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Sweep.Mark.Join

theorem side (N i j : Nat) (c : Bool) (D r : Nat) (y : Tape)
    (a : Int) (l : ↑D<a) :
    rail (load N i j c D r y) (origin N) (date N r) a=
      rail (Bank.initial N i j c) (origin N) (release N) (a-↑D) := by
  refine (translated (seed N i j c y) (origin N) D r a (length N r)).trans ?_
  apply eastCone (z:= -908)
  · intro q g
    exact Gate.right _ _ _ _ _ _ g
  unfold origin
  omega

variable {x : Row} {o : Int} {T n N : Nat}

theorem partition (h : Drifted x o T) (l : 1≤N) (r : Nat) (c : Bool)
    (w : Tape) (b : Bool) (a : Int) :
    rail (input x o T n N r w b c) (origin N) (date N r) a=
      if a<↑(address x o T n) then rail x o (visit x o T n N r w) a
      else rail (Bank.initial N 1 (rear b) c) (origin N) (release N)
        (a-↑(Port.edge x o T n)) := by
  have e := edge_eq h n
  split
  · exact (loaded h l (fits b l) (cost b) n r w c).2.1.1 a (by omega)
  exact side N 1 (rear b) c (Port.edge x o T n) r
    (receiver x o (visit x o T n N r w) (Port.edge x o T n)) a (by omega)

theorem independent (h : Drifted x o T) (l : 1≤N) (r : Nat) (c : Bool)
    (d : Nat) (w w' : Tape) (b : Bool) :
    let z := origin N
    let t := date N r
    let j := (↑(address x o T n) : Int)+↑d
    rail (input x o T n N r w b c) z t j=rail (input x o T n N r w' b c) z t j := by
  dsimp only
  rw [partition h l,partition h l,if_neg (by omega),if_neg (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
