import Rule30.HiddenTileLivePeriod

/-! A single fixed program indefinitely renews the command
switch, alternating active and masked reads. Clearing the
datum at a chosen read changes all subsequent switch values
or none of them according to the generated switch itself. -/
namespace Rule30.HiddenTile.Live

def supply : Program := fun _ => ⟨true,true⟩
def cycle := code supply 1
def phaseBit (b : Bool) (n : Nat) := b ^^ decide (n%2=1)

theorem same (n : Nat) : atStep supply n=supply := rfl

theorem seed (b : Bool) : cycle.row [b]=launch supply b :=
  encoded (s:=supply) (n:=1) (k:=0) (by decide) rfl b

theorem changes (i : Int) : cycle.row [false] i≠cycle.row [true] i ↔ i=0 :=
  unique (s:=supply) (n:=1) (k:=0) (by decide) rfl i

theorem phaseNext (b : Bool) (n : Nat) : phaseBit b (n+1)=(!phaseBit b n) := by
  unfold phaseBit
  by_cases h : n%2=1
  · rw [decide_eq_true h,decide_eq_false (by omega)];cases b <;> decide
  rw [decide_eq_false h,decide_eq_true (by omega)];cases b <;> decide

theorem alternating (b : Bool) (n : Nat) : carry supply b n=phaseBit b n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [carry,ih,phaseNext]
    cases phaseBit b n <;> rfl

theorem state (b : Bool) (n : Nat) :
    State supply (port n) (phaseBit b n) (run (cycle.row [b]) (time n)) := by
  rw [seed,←alternating]
  exact reached _ _ _

theorem cells (b : Bool) (n : Nat) :
    let x := cycle.row [b]
    run x (time n) (port n)=phaseBit b n ∧
    run x (time n+10) (port n-6)=phaseBit b n ∧
    run x (time n+10) (port n-5)=(!phaseBit b n) ∧
    run x (time n+10) (port n-4)=true := by
  dsimp only
  rw [seed,←alternating]
  exact control _ _ _

def altered (b : Bool) (n : Nat) :=
  Register.set (run (cycle.row [b]) (time n+10)) (port n-4) false

theorem updated (b : Bool) (n m : Nat) :
    State supply (port (n+1+m)) (phaseBit true m) (run (altered b n) (78+time m)) := by
  have q := (state b n).changed false
  rw [show ((phaseBit b n && false) ^^ (supply 0).flip)=true by simp [supply]] at q
  have a := q.along m
  change State supply _ (carry supply true m) _ at a
  rw [alternating,show port n-63-63*↑m=port (n+1+m) by unfold port;omega] at a
  rw [altered,run_add,run_add]
  exact a

theorem propagated (b : Bool) (n m : Nat) :
    let j := port (n+1+m)
    let t := 78+time m
    run (altered b n) t j=phaseBit true m ∧
    run (altered b n) (t+10) (j-6)=phaseBit true m ∧
    run (altered b n) (t+10) (j-5)=(!phaseBit true m) ∧
    run (altered b n) (t+10) (j-4)=true := by
  dsimp only
  rw [run_add _ (78+time m)]
  exact ⟨(updated b n m).1,(updated b n m).ready.cells⟩

theorem effect (b : Bool) (n m : Nat) :
    run (altered b n) (78+time m+10) (port (n+1+m)-6)≠
      run (cycle.row [b]) (time (n+1+m)+10) (port (n+1+m)-6) ↔
      run (cycle.row [b]) (time n+10) (port n-6)=true := by
  rw [(propagated b n m).2.1,(cells b _).2.1,(cells b n).2.1]
  induction m with
  | zero =>
    rw [Nat.add_zero,phaseNext]
    cases phaseBit b n <;> decide
  | succ m ih =>
    rw [←Nat.add_assoc,phaseNext,phaseNext]
    simpa using ih

end Rule30.HiddenTile.Live
