import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryAnchor

/-!
The genuine arithmetic comparison and the independent lower-word digits survive the compiled binary program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def assemble (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Plan) (m : Nat) (w : Script) (k : Nat) : Seeds :=
  let Y := machine x o T n N r u U c a b f m
  fun j v => anchor (Y j v) x (origin N) o (address x o T n)
    (endAt (date N r+u) m U) U w k

def Inputs (Y : Seeds) (x : Row) (o : Int) (T n N r u : Nat) (a b : Tape) :=
  ∀j v,let y := Y j v
       let s := date N r
       (∀i<n,rail y (origin N) s (address x o T i)=(if v then b else a) i) ∧
         rail y (origin N) s (address x o T n)=(bias x o T n N r u b ^^ j)

variable {x : Row} {o : Int} {T n N r u U : Nat} {a b : Tape}

theorem preservedLoad (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (a b : Tape) (f : Plan) (m : Nat)
    (Y : Seeds)
    (p : ∀j v,Keeps (Y j v) (machine x o T n N r u U c a b f m j v)
      (intercept (origin N) (address x o T n) (endAt (date N r+u) m U))) :
    Inputs Y x o T n N r u a b := by
  intro j v y s
  have e := separation g r
  have i : date N r+u≤endAt (date N r+u) m U := Nat.le_add_right _ _
  have u0 := data h l g r U c (if v then b else a) (bias x o T n N r u b ^^ j) f m
  have q (i : Nat) := (p j v).lane (o:=origin N) (t:=date N r) (d:=(address x o T i))
    (by unfold intercept;omega)
  exact ⟨fun i l => (q i).trans (u0.1 i l),(q n).trans u0.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
