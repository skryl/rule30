import Rule30.DoubleRelayBobbinEight

/-! A global bit chooses a transducer for a whole binary tape.
The scanning bit starts at this same value and returns its final
value to control the next sweep. Each transition either keeps or
toggles the scanning bit. All eight output words are independent. -/
namespace Rule30.DoubleRelay.Bobbin.Weave
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev State := Bool × Word
abbrev Script := List (Option Bool)

structure Machine where
  delta : Bool → Bool → Bool
  out : Bool → Bool → Bool → Word

def Machine.walk (m : Machine) (p q : Bool) : Word → State
  | [] => (q,[])
  | a::w =>
    let z := m.walk p (q ^^ m.delta p a) w
    (z.1,m.out p q a ++ z.2)

def Machine.turn (m : Machine) (s : State) := m.walk s.1 s.1 s.2

def Machine.state (m : Machine) (s : State) : Nat → State
  | 0 => s
  | k+1 => m.turn (m.state s k)

theorem Machine.append (m : Machine) (p q : Bool) (u v : Word) :
    m.walk p q (u++v)=
      let x := m.walk p q u
      let y := m.walk p x.1 v
      (y.1,x.2++y.2) := by
  induction u generalizing q with
  | nil => simp [walk]
  | cons b w ih => simp only [List.cons_append,walk,ih,List.append_assoc]

theorem Machine.advance (m : Machine) (s : State) (i j : Nat) :
    m.state s (i+j)=m.state (m.state s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,state,ih,state]

structure Table where
  write : Bool → Bool → Script
  read : Bool → Bool → Word

def scan (c : Table) (q : Bool) : Script → State
  | [] => (q,[])
  | none::t => scan c (!q) t
  | some b::t =>
    let z := scan c q t
    (z.1,c.read q b ++ z.2)

def turn (c : Table) (s : State) : State := scan c s.1 (s.2.flatMap (c.write s.1))

def Machine.route (m : Machine) (p a : Bool) : Script :=
  (m.out p false a).map some ++ [none] ++ (m.out p true a).map some ++
    if m.delta p a then [] else [none]

def Machine.compile (m : Machine) : Table where
  write := m.route
  read q b := if q then [] else [b]

end Rule30.DoubleRelay.Bobbin.Weave
