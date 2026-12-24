import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnEcho

/-!
The exact program, insertion into the growing register, and recurring NOR on one rule-only orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def machine (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Plan) (m : Nat) : Seeds :=
  fun j v => executeAt x o T n N r u U c (if v then b else a) (bias x o T n N r u b ^^ j) f m

variable {x : Row} {o : Int} {T n N r u U : Nat} {a b : Tape} {f : Plan} {m : Nat} {c : Bool}

theorem family (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (q : Landing x o T n U)
    (w : report x o T n N r u a=true) (e : report x o T n N r u b=false)
    (c : Bool) (f : Plan) (m : Nat) :
    Continues (machine x o T n N r u U c a b f m) x (origin N) o (date N r+u) U T n f m :=
  resume h q (normalized h l g w e c (pad f m) (total (date N r+u) m U))

theorem common (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (a b : Tape) (f : Plan) (m : Nat)
    (v : Bool) (i : Int)
    (w : i<intercept (origin N) (address x o T n) (endAt (date N r+u) m U)) :
    machine x o T n N r u U c a b f m false v i=machine x o T n N r u U c a b f m true v i :=
  uniform (zone h l g r c a b (pad f m) (total (date N r+u) m U)) x o m U v i w

theorem persistent (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧ ∀c f m,
      let s := date N r+(u+e)
      let Y := machine x o T n N r (u+e) U c a b f m
      Continues Y x (origin N) o s U T n f m ∧
        ∀j v,Echo (Y j v) (origin N+3) (address x o T n)
          (endAt s m U) (period n) (result (j && v) f m) := by
  obtain ⟨U,q⟩ := landing h n
  obtain ⟨e,v,z⟩ := selectable (n:=n) h N r u
  refine ⟨U,q,e,v,?_⟩
  intro i p
  obtain ⟨a,b,w,A,B⟩ := z i p
  refine ⟨a,b,w,?_⟩
  intro c f m s Y
  have t := family h l (by omega) q A B c f m
  exact ⟨t,fun j v => replayed h q (t.2 j v)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
