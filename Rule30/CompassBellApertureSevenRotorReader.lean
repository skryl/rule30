import Rule30.CompassBellApertureSevenRotorSchedule

namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Octo (State)

abbrev Gate := Fin 8

def gate (data invert below : Bool) : Gate := Octo.index data invert below

def program (g : Gate) : Nat :=
  [0x1dff97fddfc,0x1fdc9ebfffc,0x1bca9ebfffc,0x0feee8d7ffc,
   0x1df77c8bffc,0x1feee8d7ffc,0x1bff97fddfc,0x0fdc9ebfffc][g.val]!

def below (g : Gate) := g.val.testBit 2
def tie (g : Gate) (s : State) :=
  (g.val.testBit 0 && s.val.testBit 2 && (s.val.testBit 0 == s.val.testBit 1)) ^^ g.val.testBit 1

theorem function (x v l a b c : Bool) :
    below (gate x v l)=l ∧ tie (gate x v l) (Octo.index a b c)=((x && c && (a == b)) ^^ v) := by
  decide +revert +kernel

def span (late : Bool) (s : State) : Nat :=
  if late then 28 else [16,14,23,32,31,19,27,40][s.val]!
def word (late : Bool) (s : State) : Nat :=
  if late then [0xc7256e4,0x51a56e4,0x37256e4,0xb7256e4,
    0xb7256e4,0xff256e4,0xb7256e4,0xb7256e4][s.val]!
  else [58784,1640,8001764,1981253348,1926256356,387636,32202724,637391361764][s.val]!

def pulses (g : Gate) := (List.range 41).map (fun i => (program g).testBit i)
def reader (g : Gate) := FeedRail.rewind (pulses g) terminal

def eval (g : Gate) (l : Bool) (s : State) := if l then below g else tie g s

set_option maxHeartbeats 60000000
set_option maxRecDepth 40000

theorem checked (g : Gate) (l : Bool) (s : State) :
    Octo.trace (eval g l s) (pulses g) (span l s) (word l s)=true := by decide +revert +kernel

theorem routes {x : Nat} (g : Gate) (l : Bool) (s : State) (m : Match x (word l s) (span l s)) :
    ∃ y,y.testBit 0=eval g l s ∧ Gap (build (reader g) x) 41 (build terminal y) := by
  obtain ⟨a,v⟩ := Octo.traceSound m (checked g l s)
  have z := travelBits terminal a
  rw [show (pulses g).length=41 by simp [pulses]] at z
  exact ⟨_,v,z⟩

theorem choice {x y : Row} {d : Nat} (g : Gate) (l : Bool) (s : State)
    (a : Gap x d (paste (reader g) y)) (h : Prefix y (span l s) (word l s)) :
    Result x (eval g l s) (d+41) := by
  have v : Match (capture y 64) (word l s) (span l s) := by
    have p : span l s≤64 := (show ∀ b,∀ r : State,span b r≤64 by decide +kernel) l s
    intro i u
    rw [captured _ _ _ (by omega),h i u]
  have w := finishAt (s:=y) (by decide) (routes g l s v)
  rw [Result] at w ⊢
  split
  · rename_i z;rw [if_pos z] at w;exact a.completes w
  rename_i z;rw [if_neg z] at w
  exact fun u => w (a.eventual.mp u)

end Rule30.Watched.Control.Seven.Edge.Rotor
