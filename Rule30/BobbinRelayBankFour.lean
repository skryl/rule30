import Rule30.Pulse

/-!
Four-state transfers in the growing bank. At one fixed readout time two
raw sites hold the answer. The proof also tracks the next three ticks
on the same rays to verify what can cross an arbitrarily long blank gap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

abbrev State := Bool × Bool
abbrev Op := Bool × Bool × Bool
abbrev Tape := Nat → Op

def act (g : Op) (s : State) : State :=
  (s.1 ^^ g.1, s.2 ^^ g.2.1 ^^ (g.2.2 && s.1))

def idOp : Op := (false,false,false)

/-- Combine a lower command f and an upper command g. -/
def product (f g : Op) : Op :=
  (f.1 ^^ g.1, f.2.1 ^^ g.2.1 ^^ (f.2.2 && g.1), f.2.2 ^^ g.2.2)

theorem compose (f g : Op) (s : State) : act (product f g) s = act f (act g s) := by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨u,v,w⟩
  rcases s with ⟨x,y⟩
  decide +revert +kernel

theorem faithful (f g : Op) (e : ∀ s, act f s = act g s) : f=g := by
  have a := e (false,false)
  have b := e (true,false)
  clear e
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨u,v,w⟩
  decide +revert +kernel

theorem noncommuting :
    product (false,false,true) (true,false,false) ≠
    product (true,false,false) (false,false,true) := by decide

/-- The raw lower and higher positions on the reading row. -/
def bits (s : State) : State := (s.1 ^^ s.2,s.2)

theorem unpack (s : State) : bits (bits s) = s := by
  rcases s with ⟨x,y⟩
  decide +revert

/-- A pair (u, u OR v) records everything the two lower neighbors
can see of the raw pair (u,v). -/
abbrev Wire := Bool × Bool
abbrev Signal := Wire × Wire × Wire × Wire

def zero : Wire := (false,false)
def one : Wire := (false,true)
def two : Wire := (true,true)
def idle : Signal := (zero,zero,zero,zero)

def incoming (s : State) : Signal :=
  if s.1 then (two,two,one,if s.2 then two else zero)
  else (zero,zero,two,if s.2 then two else one)

def push (x : Bool) (w : Wire) : Wire := (x ^^ w.2, (x ^^ w.2) || w.1)

def lower (b : Bool) (s : Signal) : Signal :=
  let r := push b s.1
  let t := push r.1 s.2.1
  let u := push t.1 s.2.2.1
  (r,t,u,push u.1 s.2.2.2)

def sweep (mask : Nat) (n : Nat) (s : Signal) : Signal :=
  match n with
  | 0 => s
  | k+1 => lower (mask.testBit 0) (sweep (mask >>> 1) k s)

def size (g : Op) := if g.2.2 then 43 else 46

/-- Read the mask from its least significant bit at the lower address.
Record length depends on the conditional gate flag only. -/
def mask (g : Op) : Nat :=
  if g.2.2 then
    if g.1 then (if g.2.1 then 0x3000000000 else 0x18000000000)
    else (if g.2.1 then 0x180601800c0 else 0x18060180600)
  else
    if g.1 then (if g.2.1 then 0xc0000000000 else 0x18000000000)
    else (if g.2.1 then 0xc0300c00600 else 0xc0300c03000)

theorem lengths (g : Op) : 43 ≤ size g ∧ size g ≤ 46 := by
  unfold size
  split <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lookup (g : Op) (s : State) :
    sweep (mask g) (size g) (incoming s) = incoming (act g s) ∧
    sweep (mask g) (size g) idle = incoming (act g (false,false)) := by
  rcases g with ⟨a,b,c⟩
  rcases s with ⟨x,y⟩
  decide +revert +kernel

theorem gap (s : State) : sweep 0 6 (incoming s) = incoming s := by
  rcases s with ⟨x,y⟩
  decide +revert +kernel

theorem data (s : State) :
    ((sweep 0 3 (incoming s)).2.2.2.1,(incoming s).2.2.2.1) = bits s := by
  rcases s with ⟨x,y⟩
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
