import Rule30.CompassGrowthCounterSwitchEdit

/-!
An explicit two-register loop. The X test toggles the wire on the
nonzero exit, and accepts low on the zero exit. A nonempty Y test
clears the wire. An empty Y test keeps it. This places the last
effective clear at a data-dependent time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Parity
open Stop (detector)

def program : Program 1 := fun q =>
  if q.val=0 then ⟨.testX,true,false,true⟩ else ⟨.testY,false,false,true⟩

abbrev wins := Halts (Two.step (machine program)) (Two.stopped (machine program))
def here (q : Phase 1) (b : Bool) (x y : Nat) : State 1 := ⟨some (q,b),x,y⟩

theorem move (q : Phase 1) (b : Bool) (x y : Nat) :
    wins (here q b x y) ↔ wins (Two.step (machine program) (here q b x y)) := by
  constructor
  · rintro ⟨_|n,h⟩
    · exact False.elim (by cases (stopped program _).mp h)
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,h⟩

theorem second (b : Bool) (x : Nat) : wins (here 1 b x 0) ↔ wins (here 0 b x 0) := by
  rw [move]
  cases b <;> rfl

theorem reset (b : Bool) (x y : Nat) :
    wins (here 1 b x (y+1)) ↔ wins (here 0 false x y) := by
  rw [move]
  cases b <;> rfl

theorem toggle (b : Bool) (x y : Nat) :
    wins (here 0 b (x+1) y) ↔ wins (here 1 (!b) x y) := by
  rw [move]
  cases b <;> rfl

theorem loop : ¬wins (here 0 true 0 0) := by
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => cases (stopped program _).mp h
    | n+2 => exact ih n (by omega) h

theorem parity (b : Bool) (x : Nat) :
    wins (here 0 b x 0) ↔ b=decide (x%2=1) := by
  induction x generalizing b with
  | zero =>
    cases b
    · exact iff_of_true ⟨1,rfl⟩ rfl
    exact iff_of_false loop (by decide)
  | succ x ih =>
    rw [toggle,second,ih]
    cases b <;> simp <;> omega

theorem difference (b : Bool) (x y : Nat) :
    wins (here 0 b x (y+1)) ↔ (x-(y+1))%2=0 := by
  induction y generalizing b x with
  | _ =>
    cases x with
    | zero =>
      cases b
      · exact iff_of_true ⟨1,rfl⟩ (by omega)
      rw [move]
      apply iff_of_true _ (by omega)
      exact ⟨2,rfl⟩
    | succ x =>
      rw [toggle,reset]
      first
      | rw [parity];simp;omega
      | rename_i y ih;rw [ih];omega

theorem alarm (b : Bool) (x y : Nat) :
    detector.eventually (code.row (input program ⟨x,y⟩ b)) ↔
    if y=0 then b=decide (x%2=1) else (x-y)%2=0 := by
  rw [←correct]
  cases y with
  | zero => exact parity b x
  | succ y => exact difference b x y

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Parity
