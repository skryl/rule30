import Rule30.GridRevisitPhaseWheelRoute

/-!
Eight arrivals at each register boundary. Each section has one cold
preparation shared by all eight cases. The state is the time and phase
of a prefix in an ordinary Rule 30 orbit.
-/
namespace Rule30.LampStop.Octave
open Grid.Revisit.PhaseCounter
open HiddenFollow.Phase
open TagRelay.Sixteen
open Plan.Packed (join)

inductive Lane
  | a | b | c | d | e | f | g | h | i | j
  deriving DecidableEq, Repr

inductive Part
  | ab | bc | cb | ba | ad | da | ae | ef | fb | ag | ga | gh | hb | ai | ia | bh | aj | ja | probe
  deriving DecidableEq, Repr

inductive Op
  | idle | s01 | s12 | s23 | s34 | r345 | s56 | s67 | merge
  deriving DecidableEq, Repr

def pick {α : Type} (a b c d e f g h : α) : Fin 8 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h

def Lane.arrive : Lane → Fin 8 → Nat
  | .a => pick 4 30 38 64 72 98 106 132
  | .b => pick 30 38 64 72 98 106 132 140
  | .c => pick 18 30 52 64 72 98 120 132
  | .d => pick 30 38 64 72 98 120 132 140
  | .e => pick 30 52 64 72 98 120 132 166
  | .f => pick 4 30 52 64 72 98 120 132
  | .g => pick 30 38 64 86 98 106 132 154
  | .h => pick 18 30 52 64 86 98 120 132
  | .i => pick 30 52 64 86 98 120 132 154
  | .j => pick 30 38 64 86 98 120 132 140

def Lane.template (l : Lane) : Wheel.Part :=
  match l.arrive 0 with
  | 4 => .second
  | 18 => .third
  | _ => .first

def Lane.phase (l : Lane) := l.template.src.phase
def Lane.offset (l : Lane) (i : Fin 8) := l.arrive i-l.phase
def Lane.state (l : Lane) (i : Fin 8) : State :=
  match l.arrive i%34 with
  | 4 => .base
  | 18 => .low
  | _ => .high

def Part.src : Part → Lane
  | .ab => .a
  | .bc => .b
  | .cb => .c
  | .ba => .b
  | .ad => .a
  | .da => .d
  | .ae => .a
  | .ef => .e
  | .fb => .f
  | .ag => .a
  | .ga => .g
  | .gh => .g
  | .hb => .h
  | .ai => .a
  | .ia => .i
  | .bh => .b
  | .aj => .a
  | .ja => .j
  | .probe => .a

def Part.dst : Part → Lane
  | .ab => .b
  | .bc => .c
  | .cb => .b
  | .ba => .a
  | .ad => .d
  | .da => .a
  | .ae => .e
  | .ef => .f
  | .fb => .b
  | .ag => .g
  | .ga => .a
  | .gh => .h
  | .hb => .b
  | .ai => .i
  | .ia => .a
  | .bh => .h
  | .aj => .j
  | .ja => .a
  | .probe => .b

def Part.cost : Part → Nat
  | .ab => 897
  | .bc => 893
  | .cb => 883
  | .ba => 879
  | .ad => 897
  | .da => 879
  | .ae => 897
  | .ef => 879
  | .fb => 897
  | .ag => 897
  | .ga => 879
  | .gh => 893
  | .hb => 883
  | .ai => 897
  | .ia => 879
  | .bh => 893
  | .aj => 897
  | .ja => 879
  | .probe => 897

def Part.send : Part → Fin 8 → Fin 8
  | .ab => id
  | .bc => pick 1 0 2 3 4 5 6 7
  | .cb => id
  | .ba => id
  | .ad => pick 0 2 1 3 4 5 6 7
  | .da => id
  | .ae => id
  | .ef => pick 0 1 3 2 4 5 6 7
  | .fb => id
  | .ag => pick 0 1 2 4 3 5 6 7
  | .ga => id
  | .gh => pick 0 1 2 3 5 4 6 7
  | .hb => id
  | .ai => pick 0 1 2 3 4 6 5 7
  | .ia => id
  | .bh => pick 0 1 2 3 4 5 7 6
  | .aj => pick 0 1 2 3 3 5 6 7
  | .ja => id
  | .probe => pick 0 1 0 0 0 0 0 0

def flight (a : Part) (i : Fin 8) := a.cost+a.dst.offset (a.send i)-a.src.offset i

def seed (a : Part) (i : Fin 8) (q : Nat) :=
  join 1 1194 (Wheel.layer a.src.template q (a.src.offset i)) (a.src.state i).code

def check (a : Part) (i : Fin 8) (q cert : Nat) :=
  let n := a.src.offset i
  let s := a.dst.state (a.send i)
  let u := seed a i q
  Wheel.steady a.src.template q n && clear (flight a i) (a.src.phase+13+n) u &&
    Ending.check s.width s.code (flight a i) (1194+(a.src.state i).width) u
      0xffffffffffffffff cert

theorem bounds (a : Part) : ∀ i,
    a.src.offset i+flight a i=a.cost+a.dst.offset (a.send i) ∧
    (a.src.phase+13+a.cost)%34=a.dst.phase%34 ∧
    (a.dst.phase+a.dst.offset (a.send i))%34=(a.dst.state (a.send i)).phase%34 := by
  cases a <;> decide +kernel

end Rule30.LampStop.Octave
