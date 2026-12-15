import Rule30.CompassGrowthCounterRatesTransfer

/-!
Repeated halving. The proof calculates the terminal bit by parity,
but the launch only needs the send and withdrawal blocks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def leg (x : Nat) := push x ++ pull x

def chain : Nat → List Pins
  | 0 => leg 0
  | x+1 => leg (x+1) ++ chain ((x+1)/2)
termination_by x => x

def parity : Nat → Bool
  | 0 => false
  | x+1 => odd (x+1) ^^ parity ((x+1)/2)
termination_by x => x

def script (x y : Nat) := boot y ++ chain x

def answer (x y : Nat) (b : Bool) := (b ^^ odd y) ^^ parity x

def initial (x y : Nat) (b : Bool) := config .boot b x y

variable (b : Bool) (x y : Nat)

theorem divide (a : 0<x) :
    Path (start x b) (leg x) (start (x/2) (b ^^ odd x)) :=
  (full b x).append (half b x a)

theorem tail (a : 0<x) : chain x=leg x ++ chain (x/2) := by
  cases x with
  | zero => omega
  | succ x => rw [chain]

theorem rounds : Path (start x b) (chain x) (final (b ^^ parity x) 0) := by
  induction x using Nat.strongRecOn generalizing b with
  | ind x ih =>
    cases x with
    | zero =>
      rw [chain,parity,Bool.xor_false]
      exact (full b 0).append (empty b)
    | succ x =>
      rw [chain,parity,←Bool.xor_assoc]
      exact (divide b _ (by omega)).append (ih _ (by omega) _)

theorem entire : Path (initial x y b) (script x y) (final (answer x y b) 0) :=
  (startup b x y).append (rounds _ x)

theorem computed : eval (script x y) b=answer x y b :=
  (entire b x y).result.trans (final_label _ _)

theorem Path.decides {s : State} {v : Bool} {ps : List Pins} (h : Path s ps (final v 0)) :
    wins s ↔ v=false := by
  have a := h.reaches
  constructor
  · rintro ⟨i,g⟩
    have f : ps.length≤i := Nat.le_of_not_lt
      (fun l => h.active l ((stopped _).mp g))
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le f
    change stops (atTime _ _) at g
    rw [split,a,final_fixed] at g
    exact (final_stop _ _).mp g
  intro g
  exact ⟨ps.length,(show stops (atTime s ps.length) by
    rw [a];exact (final_stop _ _).mpr g)⟩

theorem outcome : wins (initial x y b) ↔ answer x y b=false := (entire b x y).decides

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
