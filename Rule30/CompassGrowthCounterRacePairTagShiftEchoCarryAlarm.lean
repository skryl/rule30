import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryBoard

/-!
A five-state alarm at stationary site zero. The scanner sees a
single raw bit every tick. The first high arms a test three steps
later. After that test the state is permanently inactive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry

inductive Mode
  | waiting
  | first
  | second
  | check
  | done
  deriving DecidableEq

def advance : Mode → Bool → Mode
  | .waiting,b => if b then .first else .waiting
  | .first,_ => .second
  | .second,_ => .check
  | _,_ => .done

def state (f : Stream) : Nat → Mode
  | 0 => .waiting
  | t+1 => advance (state f t) (f t)

def rings (f : Stream) (t : Nat) := state f t=.check ∧ f t=true
def firstHigh (f : Stream) (t : Nat) := f t=true ∧ ∀u<t,f u=false

variable {f : Stream} {n t u : Nat} {x y : Bool} {z : Row}

theorem waiting (e : firstHigh f t) (l : u≤t) : state f u=.waiting := by
  induction u with
  | zero => rfl
  | succ u ih => rw [state,ih (by omega),e.2 _ (by omega)];rfl

theorem done (e : firstHigh f t) (l : t+4≤u) : state f u=.done := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  induction i with
  | zero =>
    rw [Nat.add_zero,show t+4=t+1+1+1+1 from rfl,state,state,state,state,
      waiting e (Nat.le_refl t),e.1]
    rfl
  | succ i ih => rw [←Nat.add_assoc,state,ih (by omega)];rfl

theorem once (e : firstHigh f t) (u : Nat) :
    rings f u ↔ u=t+3 ∧ f (t+3)=true := by
  by_cases p : u≤t
  · simp [rings,waiting e p,show u≠t+3 by omega]
  by_cases q : t+4≤u
  · simp [rings,done e q,show u≠t+3 by omega]
  rcases show u=t+1 ∨ u=t+2 ∨ u=t+3 by omega with h|h|h
  · rw [h,rings,state,waiting e (Nat.le_refl _),e.1]
    simp [advance]
  · rw [h,rings,show t+2=t+1+1 from rfl,state,state,waiting e (Nat.le_refl _),e.1]
    simp [advance]
  rw [h,rings,show t+3=t+1+1+1 from rfl,state,state,state,waiting e (Nat.le_refl _),e.1]
  simp [advance]

theorem onset (e : packet z (start n) y x) : firstHigh (signal z 0) (arrival n) :=
  ⟨(tested_packet e).tip,fun _ l => early e l⟩

theorem exact_alarm (e : packet z (start n) y x) (t : Nat) :
    rings (signal z 0) t ↔ t=arrival n+3 ∧ (x ^^ y)=true := by
  rw [once (onset e),(exposed (tested_packet e)).2.2.2]

theorem correct (e : packet z (start n) y x) :
    Halts CTS.next CTS.halted (CTS.initial program (input n y x)) ↔
      ∃t,rings (signal z 0) t := by
  rw [halts]
  constructor
  · intro p
    exact ⟨_,(exact_alarm e _).mpr ⟨rfl,p⟩⟩
  rintro ⟨t,h⟩
  exact ((exact_alarm e t).mp h).2

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
