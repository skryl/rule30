import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryLaunch

/-!
The arithmetic conjunction feeds an arbitrary program of binary operations and permanent recall.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Assembly (Y : Seeds) (x : Row) (z o : Int) (s U T n : Nat)
    (f : Plan) (m : Nat) (w : Script) (k : Nat) :=
  let d := (↑(address x o T n) : Int)
  let t := endAt s m U
  let u := dateAt t (4*k)
  let Z := place z (4*k)+3
  Computes Y z d s f m ∧
    (∀j v,let b := result (j && v) f m
          Fixed (Y j v) u ∧
            Executed (Y j v) z d t b w (4*k) ∧
            Stored (Y j v) x Z o u U T n (fold b w (4*k)) ∧
            Echo (Y j v) Z d u (period n) (fold b w (4*k))) ∧
    ∀v i,i<intercept z d t → Y false v i=Y true v i

variable {x : Row} {o : Int} {T n N r u U : Nat} {a b : Tape}

theorem assembled (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (q : Landing x o T n U)
    (A : report x o T n N r u a=true) (B : report x o T n N r u b=false)
    (c : Bool) (f : Plan) (m : Nat) (w : Script) (k : Nat) :
    Inputs (assemble x o T n N r u U c a b f m w k) x o T n N r u a b ∧
    Assembly (assemble x o T n N r u U c a b f m w k) x (origin N) o
      (date N r+u) U T n f m w k := by
  let s := date N r+u
  let t := endAt s m U
  let Y := machine x o T n N r u U c a b f m
  have R := (family h l g q A B c f m).1
  have P (j v : Bool) : block (Y j v) (origin N) (address x o T n) t=
      home (result (j && v) f m) := by
    have a := (normalized h l g A B c (pad f m) (total s m U)) j v _ (Nat.le_refl _)
    have e := (bound s m U).1
    rw [padded,show min (total s m U) m=m by omega] at a
    unfold Y machine executeAt t s
    simp only
    rw [blockKept _ _ _ _ _ _ (Nat.le_refl _)]
    exact a
  have W (j v : Bool) := anchoring h q (P j v) (bound s m U).2.2
    (fixed h l g q A B c f m j v) w k
  refine ⟨preservedLoad h l g r U c a b f m _ (fun j v => (W j v).1),
    ?_,fun j v => (W j v).2,?_⟩
  · intro j v i u
    have e : s+length i≤t := before u
    exact ((W j v).1.face (by unfold intercept;omega)).trans (R j v i u)
  intro v
  exact anchorWest (P false v) (P true v) (boundaryOf h l g r U c a b f m v)
    (common h l g r U c a b f m v) x o U w k

theorem selectableAssembly (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f m w k,Inputs (assemble x o T n N r (u+e) U c a b f m w k)
        x o T n N r (u+e) a b ∧ Assembly (assemble x o T n N r (u+e) U c a b f m w k)
        x (origin N) o (date N r+(u+e)) U T n f m w k := by
  obtain ⟨U,q⟩ := landing h n
  obtain ⟨e,p,z⟩ := selectable (n:=n) h N r u
  refine ⟨U,q,e,p,?_⟩
  intro i l'
  obtain ⟨a,b,t,A,B⟩ := z i l'
  exact ⟨a,b,t,assembled h l (by omega) q A B⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
