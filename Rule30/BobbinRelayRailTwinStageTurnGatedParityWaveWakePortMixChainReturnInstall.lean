import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnExterior

/-!
The original logical data and the arithmetic pulse survive the terminal preload.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def executeAt (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (w : Tape) (b : Bool) (f : Plan) (m : Nat) :=
  let s := date N r+u
  let d := address x o T n
  let y := runAt x o T n N r u c w b (pad f m) (total s m U)
  restart y x (origin N) o d (endAt s m U) U

variable {x : Row} {o : Int} {T n N u : Nat}

theorem launch (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) :
    let y := executeAt x o T n N r u U c w b f m
    let z := origin N
    (∀a : Int,↑(depth N 1 (rear b)+413+Port.edge x o T n : Nat)<a → y a=false) ∧
    ∀t≤date N r,∀a : Int,0≤a → rail y z t a=rail (input x o T n N r w b c) z t a := by
  intro y z
  let s := date N r+u
  let v := fun _ : Nat => false
  have p := patch h l g r c w b (pad f m) (total s m U) v v 0
  have j : s≤endAt s m U := Nat.le_add_right _ _
  have e := separation g r
  have a : intercept (origin N) (address x o T n) s≤0 := by unfold s;omega
  refine ⟨eastern j a p.2.1,?_⟩
  intro t q i v
  refine (unchanged (x:=x) (y:=runAt x o T n N r u c w b (pad f m) (total s m U))
    (z:=origin N) (o:=o) (U:=U) j
    (show (↑(address x o T n) : Int)≤2*(↑s-↑(date N r)) by unfold s;omega) t q i v).trans ?_
  exact p.2.2 _ q _ v

theorem data (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) :
    let y := executeAt x o T n N r u U c w b f m
    let z := origin N
    let t := date N r
    (∀i<n,rail y z t (address x o T i)=w i) ∧ rail y z t (address x o T n)=b := by
  intro y z t
  have p := (launch h l g r U c w b f m).2 t (Nat.le_refl _)
  have q := loaded h l (fits b l) (cost b) n r w c
  refine ⟨?_,(p (address x o T n) (by omega)).trans (q.2.2.trans (supplied b))⟩
  intro i v
  exact (p (address x o T i) (by omega)).trans ((inputs h q.2.1 i v).trans (word h n N r w i v))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
