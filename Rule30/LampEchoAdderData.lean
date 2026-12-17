import Rule30.LampEchoResult

/-!
Now both raw operands vary. A constant pulse brings all four cases
to the same station, with no selection between output channels. The
remaining word carries both inputs to different NAND instructions.
-/
namespace Rule30.Quick.LampEcho.Adder

set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 5000

def start (a b : Bool) (u : Nat) := LampRelay.input 0 15 a b u
def seed (a b : Bool) (u : Nat) := LampRelay.memory 0 15 a b u

def head (a b : Bool) : Nat :=
  if b then
    if a then 0x24f3ce15d7f59d7123f4c1610324f5d38d8d94df063c648388
    else 0x37b9c8af784ea89e9f04e78b346d3bdb94de12ba063c648388
  else
    if a then 0xdcc80e1c7455c91f24c64e91ca414846114064b676ac048388
    else 0x21811c76c33066293f8049d2d2a77712a0b110ba60f6e48388

private theorem table : ∀ a b : Bool,
    ((LampRelay.route 0 (payload 15 a b) >>> 13)%2^200)=head a b := by decide +kernel

variable (a b : Bool) (u : Nat)

theorem literalInput (i : Int) :
    start a b u i=if i=921 then a else if i=923 then b else start false false u i :=
  LampRelay.raw _ _ _ _ _ i

theorem encoded (w : List Bool) :
    (LampRelay.code 0 15).row (a::b::w)=start a b (Seven.Jump.saved w) :=
  LampRelay.encoded _ _ _ _ _

theorem known : Agree (seed a b u) (head a b) 200 := by
  have h := suffix 0 15 a b u (fits 15 a b u)
  rw [show LampRelay.station (LampRelay.choice 15 a b)=13 by cases a <;> cases b <;> decide] at h
  intro i l
  rw [←table a b,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h i (by omega)

theorem ready : Ready (seed a b u) := LampRelay.ready _ _ _ _ _

theorem ordinary (t : Nat) :
    run (start a b u) (4263+t)=run (row (seed a b u)) t := by
  have p : Program.value 15 a b=true := by cases a <;> cases b <;> decide
  rw [start,LampRelay.input,←LampRelay.shift,(LampRelay.agrees _ _ _).mpr p]
  exact LampRelay.active 0 15 a b u t

theorem boundary (k : Nat) :
    run (start a b u) (4263+8*k)=row (word (seed a b u) k) := by
  rw [ordinary,(ready a b u).round]

end Rule30.Quick.LampEcho.Adder
