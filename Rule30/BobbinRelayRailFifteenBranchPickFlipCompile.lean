import Rule30.BobbinRelayRailFifteenGrowthConditional

/-!
A five-instruction compiler for every one-bit controller with a
signed unit counter update. Four alternating tests add zero, one
or two pulses according to the stored bit. The last instruction
writes either a constant, the old bit or its complement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev Table := Bool → Bool × Fin 3

inductive Op where
  | hold
  | toggle
  | pulseIf
  | write (b : Bool)
  deriving Repr, DecidableEq

namespace Op

def next (b : Bool) : Op → Bool
  | .hold => b
  | .toggle | .pulseIf => !b
  | .write v => v

def gain (b : Bool) : Op → Nat
  | .pulseIf => (!b).toNat
  | _ => 0

end Op

def effect (b : Bool) : List Op → Bool × Nat
  | [] => (b,0)
  | o::z =>
    let a := effect (o.next b) z
    (a.1,o.gain b+a.2)

def phase (k : Nat) (v : Fin 3) : Op :=
  if k≤v.val then .pulseIf else .toggle

def logic (x y : Bool) : Op :=
  if x=y then .write x else if x then .toggle else .hold

def instructions (x y : Bool × Fin 3) : List Op :=
  [phase 1 x.2,phase 1 y.2,phase 2 x.2,phase 2 y.2,logic x.1 y.1]

def compile (t : Table) := instructions (t false) (t true)

theorem total (x y : Bool × Fin 3) (b : Bool) :
    effect b (instructions x y)=let p := if b then y else x; (p.1,p.2.val) := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  decide +revert +kernel

theorem correct (t : Table) (b : Bool) : effect b (compile t)=((t b).1,(t b).2.val) := by
  rw [compile,total]
  cases b <;> rfl

theorem cost (t : Table) : (compile t).length=5 := rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
