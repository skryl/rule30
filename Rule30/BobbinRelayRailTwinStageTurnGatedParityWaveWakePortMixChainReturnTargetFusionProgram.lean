import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionStation

/-!
A generated arithmetic comparison and a lower-word bit seed two controlled physical choices on a fixed pair of exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def craft (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Op) (w : Bool) (code m : Nat) : Seeds :=
  let Y := machine x o T n N r u U c a b (fun _ => id) 0
  let z := origin N
  let d := (↑(address x o T n):Int)
  let t := endAt (date N r+u) 0 U
  fun j v => place (load (Y j v) z d t f w code m) z d (t+195+m)

def Board (Y : Seeds) (x : Row) (o : Int) (T n N r u U : Nat) (a b : Tape)
    (f : Op) (w : Bool) (m : Nat) (g h : Op) :=
  let d := (↑(address x o T n) : Int)
  let s := date N r
  let t := endAt (s+u) 0 U
  let z := origin N - biasAt (origin N) d (t+195+m)
  (∀j v,let y := Y j v
        let q := j && v
        let e := f q w
        (∀i<n,rail y z s (address x o T i)=(if v then b else a) i) ∧
        rail y z s d=(bias x o T n N r u b ^^ j) ∧
        Station y z d t q e (g q e) (h q e) m) ∧
    ∀v i,i<intercept z d t → Y false v i=Y true v i

variable {x : Row} {o : Int} {T n N r u U k m : Nat} {a b : Tape} {g h : Op}

theorem run (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (q : Landing x o T n U)
    (A : report x o T n N r u a=true) (B : report x o T n N r u b=false)
    (c : Bool) (f : Op) (w : Bool) (rte : Routes k m g h) :
    Board (craft x o T n N r u U c a b f w k m) x o T n N r u U a b f w m g h := by
  let s := date N r+u
  let t := endAt s 0 U
  let F : Plan := fun _ => id
  let d := (↑(address x o T n):Int)
  let Y := machine x o T n N r u U c a b F 0
  let Z : Seeds := fun j v => load (Y j v) (origin N) d t f w k m
  have P (j v : Bool) : block (Y j v) (origin N) d t=home (j && v) := by
    have a := (normalized z l p A B c (pad F 0) (total s 0 U)) j v _ (Nat.le_refl _)
    rw [padded,Nat.min_zero] at a
    unfold Y machine executeAt t s
    simp only
    rw [blockKept _ _ _ _ _ _ (Nat.le_refl _)]
    exact a
  have e := preservedLoad z l p r U c a b F 0 Z (fun j v =>
    (launch (Y j v) (origin N) d t f w k m).1)
  constructor
  · intro j v
    have h := station (P j v) (fixed z l p q A B c F 0 j v) f w rte
    refine ⟨?_,?_,h⟩
    · intro i g
      exact (congrFun (placed (Z j v) (origin N) d (t+195+m) (date N r)) _).trans ((e j v).1 i g)
    exact (congrFun (placed (Z j v) (origin N) d (t+195+m) (date N r)) _).trans (e j v).2
  intro v i g
  have e := commonLaunch (boundaryOf z l p r U c a b F 0 v)
    (common z l p r U c a b F 0 v) f w k m
  exact e (i+biasAt (origin N) d (t+195+m)) (by unfold t s d;unfold intercept at *;omega)

theorem selectableBoard (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w k m g h,Routes k m g h →
        Board (craft x o T n N r (u+e) U c a b f w k m) x o T n N r (u+e) U a b f w m g h := by
  obtain ⟨U,q⟩ := landing z n
  obtain ⟨e,t,y⟩ := selectable (n:=n) z N r u
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,A,B⟩ := y i j
  exact ⟨a,b,v,fun c f w _ _ _ _ rte => run z l (by omega) q A B c f w rte⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
