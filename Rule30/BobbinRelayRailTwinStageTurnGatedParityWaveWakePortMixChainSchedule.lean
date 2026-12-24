import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainOperands

/-!
For any designated lower bit, one phase yields a raw AND and every subsequent unary command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Compile the rows with one fixed input polarity for the arithmetic bit. -/
def rows (x : Row) (o : Int) (T n N r u : Nat) (c : Bool) (a b : Tape)
    (f : Plan) (m : Nat) : Seeds :=
  fun j v => runAt x o T n N r u c (if v then b else a) (bias x o T n N r u b ^^ j) f m

def Computes (X : Seeds) (o d : Int) (s : Nat) (f : Plan) (m : Nat) :=
  ∀j v : Bool,∀i≤m,block (X j v) o d (s+length i)=home (result (j && v) f i)

variable {x : Row} {o : Int} {T n N r u : Nat} {a b : Tape}

theorem normalized (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (w : report x o T n N r u a=true) (e : report x o T n N r u b=false)
    (c : Bool) (f : Plan) (m : Nat) :
    Computes (rows x o T n N r u c a b f m) (origin N)
      (address x o T n) (date N r+u) f m := by
  intro j v i p
  let V := if v then b else a
  let J := bias x o T n N r u b ^^ j
  have z : ((bias x o T n N r u V ^^ J) && !report x o T n N r u V)=(j && v) := by
    unfold V J
    cases v
    · simp [w]
    simp only [if_true,e,Bool.not_false,Bool.and_true]
    cases bias x o T n N r u b <;> cases j <;> rfl
  have q := (capture h l g r c V J f m).2.2 i p
  rw [z] at q
  exact q

theorem choices (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧ ∀c f m,
      Computes (rows x o T n N r (u+e) c a b f m) (origin N)
        (address x o T n) (date N r+(u+e)) f m := by
  obtain ⟨e,v,s⟩ := selectable (n:=n) h N r u
  refine ⟨e,v,?_⟩
  intro i p
  obtain ⟨a,b,w,q,z⟩ := s i p
  exact ⟨a,b,w,normalized h l (by omega) q z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
