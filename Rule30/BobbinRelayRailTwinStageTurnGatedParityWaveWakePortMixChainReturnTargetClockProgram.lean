import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockLaunch

/-!
Generated arithmetic and lower-word data control another live digit without destroying the low digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def program (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Op) (w : Bool) (k : Nat) : Seeds :=
  let Y := machine x o T n N r u U c a b (fun _ => id) 0
  fun j v => boot (Y j v) x (origin N) o (address x o T n)
    (endAt (date N r+u) 0 U) U f w k

def Program (Y : Seeds) (x : Row) (o : Int) (T n N r u U : Nat) (a b : Tape)
    (f : Op) (w : Bool) (k : Nat) :=
  let d := (↑(address x o T n) : Int)
  let z := origin N
  let t := endAt (date N r+u) 0 U
  Inputs Y x o T n N r u a b ∧
    (∀j v,Active (Y j v) z d t (j && v) w f (4*k+1) ∧
      Fixed (Y j v) (t+span k) ∧
      Stored (Y j v) x (z+3) o (t+span k) U T n (!(j && v)) ∧
      Echo (Y j v) (z+3) d (t+span k) (period n) (!(j && v))) ∧
    ∀v i,i<intercept z d t → Y false v i=Y true v i

variable {x : Row} {o : Int} {T n N r u U : Nat} {a b : Tape}

theorem execute (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (q : Landing x o T n U)
    (A : report x o T n N r u a=true) (B : report x o T n N r u b=false)
    (c : Bool) (f : Op) (w : Bool) (k : Nat) :
    Program (program x o T n N r u U c a b f w k) x o T n N r u U a b f w k := by
  let s := date N r+u
  let t := endAt s 0 U
  let F : Plan := fun _ => id
  let Y := machine x o T n N r u U c a b F 0
  have P (j v : Bool) : block (Y j v) (origin N) (address x o T n) t=home (j && v) := by
    have a := (normalized h l g A B c (pad F 0) (total s 0 U)) j v _ (Nat.le_refl _)
    rw [padded,Nat.min_zero] at a
    unfold Y machine executeAt t s
    simp only
    rw [blockKept _ _ _ _ _ _ (Nat.le_refl _)]
    exact a
  refine ⟨preservedLoad h l g r U c a b F 0 _ (fun j v =>
    (preserves (Y j v) x (origin N) o (address x o T n) t U f w k).1),?_,?_⟩
  · exact fun j v => operate h q (P j v) (bound s 0 U).2.2 (fixed h l g q A B c F 0 j v) f w k
  intro v
  exact stageCommon (boundaryOf h l g r U c a b F 0 v) (common h l g r U c a b F 0 v) x o U f w k

theorem selectableProgram (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w k,Program (program x o T n N r (u+e) U c a b f w k)
        x o T n N r (u+e) U a b f w k := by
  obtain ⟨U,q⟩ := landing h n
  obtain ⟨e,p,z⟩ := selectable (n:=n) h N r u
  refine ⟨U,q,e,p,?_⟩
  intro i l'
  obtain ⟨a,b,t,A,B⟩ := z i l'
  exact ⟨a,b,t,execute h l (by omega) q A B⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
