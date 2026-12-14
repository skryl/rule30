import Rule30.WatchDuetAligned

/-!
Three ways to program a single moving station. The controller changes
only its 50 middle pulses. All commands take 380 ticks, all shift the
pair 132 sites to the left and all admit any right-hand continuation.
-/
namespace Rule30.Watched.Control.Motion.Duet.Sync

inductive Key
  | spin
  | swap
  | fold
  deriving DecidableEq, Repr

def signal : Key → Nat
  | .spin => 772269325926367
  | .swap => 976228571394015
  | .fold => 1076414902552953

def transform : Key → Map
  | .spin => perm 3 1 0 2
  | .swap => perm 1 0 2 3
  | .fold => perm 2 3 0 2

def block (k : Key) : Program :=
  stage 0 0 0 0 4 ++ stage 50 (signal k) 0 0 7

theorem size (k : Key) : width (block k)=132 ∧ time (block k)=380 := by
  cases k <;> decide +kernel

def test (k : Key) (i : State) (limit : Nat) :=
  check limit 42 (· == word (transform k i)) (block k) ⟨42,[word i]⟩

theorem holds {i : State} {x limit : Nat} {k : Key}
    (a : test k i limit=true) (h : Holds x i) :
    legal (block k) x=true ∧ Holds (result (block k) x) (transform k i) := by
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨42,[word i]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

end Rule30.Watched.Control.Motion.Duet.Sync
