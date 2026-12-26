import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetDriven

/-!
Loaded arithmetic, separately chosen target writes, and permanent recall from a single initial row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def board (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Plan) (m : Nat) (w : Nat → Bool) (k z : Nat) : Seeds :=
  let p := first (date N r+u) U m k
  machine x o T n N r u U c a b (script f w m p k) (finish p k z)

def Program (Y : Seeds) (x : Row) (z o : Int) (s U T n : Nat)
    (f : Plan) (m : Nat) (w : Nat → Bool) (k loops : Nat) :=
  let p := first s U m k
  let t := s+length (last p k)+12*loops
  let d := (↑(address x o T n) : Int)
  Computes Y z d s f m ∧
    (∀j v,let b := result (j && v) f m
          Fixed (Y j v) t ∧
            Output (Y j v) z d s p k loops w b ∧
            Stored (Y j v) x (z+3) o t U T n b ∧
            Echo (Y j v) (z+3) d t (period n) b) ∧
    ∀v i,i<intercept z d t → Y false v i=Y true v i

variable {x : Row} {o : Int} {T n N r u U : Nat} {a b : Tape}

theorem control (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (q : Landing x o T n U)
    (A : report x o T n N r u a=true) (B : report x o T n N r u b=false)
    (c : Bool) (f : Plan) (m : Nat) (w : Nat → Bool) (k z : Nat) :
    Program (board x o T n N r u U c a b f m w k z) x (origin N) o
      (date N r+u) U T n f m w k z := by
  let s := date N r+u
  let p := first s U m k
  let F := script f w m p k
  let M := finish p k z
  let Y := board x o T n N r u U c a b f m w k z
  have stage := family h l g q A B c F M
  have sch := schedule s U m k z
  have endTime : endAt s M U=s+length (last p k)+12*z := sch.2.2.2
  have ready (j v : Bool) :
      (∀i≤m,block (Y j v) (origin N) (address x o T n) (s+length i)=
        home (result (j && v) f i)) ∧
      Output (Y j v) (origin N) (address x o T n) s p k z w (result (j && v) f m) ∧
      result (j && v) F M=result (j && v) f m := by
    obtain ⟨r',d⟩ := delivered h l g r U c a b F M j v
    exact complete d sch.1 (stage.1 j v)
  refine ⟨fun j v => (ready j v).1,?_,?_⟩
  · intro j v bit
    have e := stage.2 j v
    have r0 := (ready j v).2.2
    have y := fixed h l g q A B c F M j v
    rw [r0] at e
    have e' := replayed h q e
    change Stored (Y j v) x (origin N+3) o (endAt s M U) U T n bit at e
    change Fixed (Y j v) (endAt s M U) at y
    change Echo (Y j v) (origin N+3) (address x o T n) (endAt s M U) (period n) bit at e'
    rw [endTime] at e e' y
    exact ⟨y,(ready j v).2.1,e,e'⟩
  intro v i u0
  apply common h l g r U c a b F M
  change i<intercept (origin N) _ (endAt s M U)
  rw [endTime]
  exact u0

theorem selectableProgram (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f m w k z,Program (board x o T n N r (u+e) U c a b f m w k z)
        x (origin N) o (date N r+(u+e)) U T n f m w k z := by
  obtain ⟨U,q⟩ := landing h n
  obtain ⟨e,w,z⟩ := selectable (n:=n) h N r u
  refine ⟨U,q,e,w,?_⟩
  intro i l'
  obtain ⟨a,b,t,A,B⟩ := z i l'
  exact ⟨a,b,t,control h l (by omega) q A B⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
