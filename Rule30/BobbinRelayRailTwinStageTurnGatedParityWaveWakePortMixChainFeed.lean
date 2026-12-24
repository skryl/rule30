import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainOrbit

/-!
A computable feed encoder using two previously untouched initial cells per tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The two incoming material cells of one command. -/
abbrev Pair := Bool × Bool

abbrev Feed := Nat → Pair

def wire (y : Row) (o d : Int) (t : Nat) : Pair :=
  (rail y o t (d-2),rail y o t (d-1))

def Delivers (y : Row) (o d : Int) (s : Nat) (f : Feed) (k : Nat) :=
  ∀j<k,wire y o d (s+j)=f j

def intercept (o d : Int) (s : Nat) := o-2*↑s+d

/-- Compute the next two changes to the initial row, using the
partially compiled row and the requested material command. -/
def ask (x : Row) (H : Int) (j t : Nat) (f : Pair) : Pair :=
  let a := line H j-1
  let b := Rule30.run x t (↑t+a) ^^ f.2
  let w := toggle x a b
  let c := Rule30.run w t (↑t+line H (j+1)) ^^ f.1
  (b,c)

/-- Reverse triangular synthesis. Only the initial row changes. -/
def supply (x : Row) (H : Int) (s : Nat) (f : Feed) : Nat → Tape × Tape
  | 0 => (fun _ => false,fun _ => false)
  | j+1 =>
    let r := supply x H s f j
    let p := ask (edit x H r.1 r.2 j) H j (s+j) (f j)
    (setBit r.1 j p.1,setBit r.2 j p.2)

def program (x : Row) (o d : Int) (s : Nat) (f : Feed) (k : Nat) : Row :=
  let H := intercept o d s
  let z := supply x H s f k
  edit x H z.1 z.2 k

theorem requested (x : Row) (o d : Int) (s j : Nat) (f : Pair) (z p : Tape) :
    let H := intercept o d s
    let q := ask (edit x H z p j) H j (s+j) f
    wire (edit x H (setBit z j q.1) (setBit p j q.2) (j+1)) o d (s+j)=f := by
  intro H q
  let y := edit x H z p j
  let w := toggle y (line H j-1) q.1
  let t := s+j
  have l : line H (j+1)<line H j-1 := by unfold line;omega
  have a := invert y (line H j-1) q.1 t
  have b := invert w (line H (j+1)) q.2 t
  have cancel (a b : Bool) : (a ^^ (a ^^ b))=b := by cases a <;> cases b <;> rfl
  have m : Rule30.run w t (↑t+(line H j-1))=f.2 := a.1.trans (cancel _ _)
  have n : Rule30.run (toggle w (line H (j+1)) q.2) t (↑t+line H (j+1))=f.1 :=
    b.1.trans (cancel _ _)
  rw [fresh]
  change wire (toggle w (line H (j+1)) q.2) o d t=f
  unfold wire rail
  rw [show o-↑t+(d-2)=↑t+line H (j+1) by unfold line H intercept t;omega,
    show o-↑t+(d-1)=↑t+(line H j-1) by unfold line H intercept t;omega,
    n,b.2 _ (by omega),m]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
