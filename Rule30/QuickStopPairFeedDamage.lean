import Rule30.QuickStopPairFeedAlarm

/-! Separate interventions change the two delivered bits while
preserving the entire preceding tape, its front, write enable, and the
immediate alarm decision. These interventions define new trajectories. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

inductive Change where | low | high | both

def replace : Change → Row → Row
  | .low, x => Triplet.flip x 30
  | .high, x => Triplet.flip x 34
  | .both, x => Triplet.flip (Triplet.flip x 30) 34

def pair : Change → Tandem.Word
  | .low => [true,true]
  | .high => [false,false]
  | .both => [true,false]

def patch : Change → Nat → Nat
  | .low, z => z ^^^ 2^29
  | .high, z => z ^^^ 2^33
  | .both, z => z ^^^ 2^29 ^^^ 2^33

def altered (late other : Bool) (d : Change) :=
  replace d (run (normal late other) (tick late))

def arrivalWord (late other : Bool) :=
  packed (inA late other) (inB late other) (if late then 4 else 2)

theorem stamp (late other : Bool) :
    run (normal late other) (tick late)=seedRow (arrivalWord late other) := by
  have m := (Tandem.bound (inA late other) (inB late other)).1
  have t := snapshot (inA late other) (inB late other) (j:=if late then 4 else 2)
    (by split <;> omega)
  rw [command,show 22*(if late then 4 else 2)=tick late by cases late <;> decide] at t
  exact t

theorem edited (late other : Bool) (d : Change) :
    altered late other d=seedRow (patch d (arrivalWord late other)) := by
  rw [altered,stamp]
  cases d
  · exact Triplet.one _ 29
  · exact Triplet.one _ 33
  rw [replace,show (30:Int)=1+↑(29:Nat) by decide,Triplet.one]
  exact Triplet.one _ 33

theorem exact_change (x : Row) (d : Change) (i : Int) :
    replace d x i≠x i ↔
      (i=30 ∧ d≠.high) ∨ (i=34 ∧ d≠.low) := by
  cases d
  · simp [replace,Triplet.unique]
  · simp [replace,Triplet.unique]
  by_cases e : i=34
  · subst i
    simp [replace,Triplet.flip]
  rw [replace,Triplet.flip,if_neg (Ne.symm e),Triplet.unique]
  simp [e]

theorem alteration (late other : Bool) (d : Change) :
    tape (altered late other d)=dropPrefix late other ++ pair d ∧
    head (altered late other d)=head (run (normal late other) (tick late)) ∧
    gate (altered late other d)=gate (run (normal late other) (tick late)) ∧
    delay (altered late other d)=delay (run (normal late other) (tick late)) := by
  rw [edited,stamp,tape,head,head,gate,gate,Tandem.wires_seed,Tandem.wires_seed,
    delay,delay,(east _ 27).read (by decide),(east _ 27).read (by decide)]
  cases late <;> cases other <;> cases d <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.PairFeed
