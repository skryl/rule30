import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainStage

/-!
Identify the two raw operands in terms of the debit and the unmodified lower register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Arithmetic polarity after u ticks of the unmodified reference. -/
def bias (x : Row) (o : Int) (T n N r u : Nat) (w : Tape) :=
  let s := visit x o T n N r w
  let d := address x o T n
  rail x o (s+u) d ^^ rail x o s d

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem operands (h : Drifted x o T) (a : 1≤N) (n r u : Nat) (c : Bool)
    (w : Tape) (b : Bool) :
    let y := input x o T n N r w b c
    let t := date N r+u
    let d := (↑(address x o T n) : Int)
    rail y (origin N) t d=(bias x o T n N r u w ^^ b) ∧
      rail y (origin N) t (d-4)=report x o T n N r u w := by
  intro y t d
  let s := visit x o T n N r w
  have g := loaded h a (fits b a) (cost b) n r w c
  rw [supplied] at g
  have q := ready (current x o T n N r w).1 n (Nat.lt_succ_self _)
  have e : Toggle x o d s (period n) :=
    fun _ l => (taps h n).2.2.2 _ (Nat.le_trans q l)
  have v : rail y (origin N) (date N r) d=(rail x o s d ^^ (rail x o s d ^^ b)) := by
    rw [show rail y (origin N) (date N r) d=b from g.2.2]
    cases rail x o s d <;> cases b <;> rfl
  refine ⟨(follows e g.2.1.1 v u).trans ?_,stays g.2.1.1 u _ (by unfold d;omega)⟩
  rw [←Bool.xor_assoc]
  rfl

theorem capture (h : Drifted x o T) (a : 1≤N) (l : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) :
    let y := runAt x o T n N r u c w b f m
    let t := date N r+u
    let d := (↑(address x o T n) : Int)
    rail y (origin N) t d=(bias x o T n N r u w ^^ b) ∧
    rail y (origin N) t (d-4)=report x o T n N r u w ∧
    ∀j≤m,block y (origin N) d (t+length j)=home
      (result ((bias x o T n N r u w ^^ b) && !report x o T n N r u w) f j) := by
  have q := stage h a l r c w b f m
  have g := operands h a n r u c w b
  intro y t d
  refine ⟨(q.2.2.2.2.1 _ _ (by unfold t d;omega)).trans g.1,q.1.trans g.2,?_⟩
  intro j v
  rw [←g.1,←g.2]
  exact q.2.2.2.2.2.2 j v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
