import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGatePath

/-!
Five raw bits first generate the OR intermediate. Two ordinary ticks give OR or NOR according to the last bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def mix (a b d e z : Bool) :=
  (z ^^ (e || d)) ^^ ((e ^^ (d || b)) || (d ^^ (b || a)))

theorem localTwo (x : Row) (t q : Nat) :
    layer x (t+2) (q+4)=mix (layer x t q) (layer x t (q+1)) (layer x t (q+2))
      (layer x t (q+3)) (layer x t (q+4)) := by
  rw [Bank.update x (t+1) (q+2),Bank.update x t (q+2),Bank.update x t (q+1),
    Bank.update x t q]
  rfl

theorem gate (x : Row) (t q : Nat) (p : Bool) (s : Nat) :
    let y := pick x t q p s
    reply x t q p s=mix (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let r := q+1+index s p 0
  have e (i : Nat) : q+1+index s p i=r+i := by unfold r index;omega
  dsimp only [reply,pick]
  rw [e 4,localTwo,e 1,e 2,e 3]

structure Job where
  a : Bool
  b : Bool
  negate : Bool

abbrev Menu := Bool → Nat → Option Job

def symbol : Option Job → Tape
  | none => fun j => decide (j=2)
  | some g => fun j =>
    match j with
    | 0 => g.a | 1 => g.b | 4 => g.negate | _ => false

def value : Option Job → Bool
  | none => false
  | some g => g.negate ^^ (g.a || g.b)

theorem truth (g : Option Job) :
    let t := symbol g
    t 2=g.isNone ∧ mix (t 0) (t 1) (t 2) (t 3) (t 4)=value g := by
  cases g with
  | none => decide
  | some g =>
    obtain ⟨a,b,c⟩ := g
    cases a <;> cases b <;> cases c <;> decide

def words (m : Menu) : Tape :=
  fun j => symbol (m (branch j) (j/10)) (j%5)

theorem recover (m : Menu) (p : Bool) (s i : Nat) (l : i<5) :
    words m (index s p i)=symbol (m p s) i := by
  rw [words,(cells p l).1,(cells p l).2.1,(cells p l).2.2]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
