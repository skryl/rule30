import Rule30.DoublePortCutoff

/-!
One bit retained between command boundaries suffices to remove every
future alias of a zero. Each live trial parses the current fields and
reads the clock up to a precision chosen by those fields. The first
observation of two negative amounts switches the bit permanently.
-/
namespace Rule30.Double.Depth.Signed
open Ruler
open Mask (Table)

def ended (s : State) := decide (s.b<0 ∧ s.c<0)

/-- A trial returns the two zero flags and the bit to retain. If its
record allowance is too small it produces no output. -/
def trial (x : Row) (h : Nat) (stop : Bool) : Option (Nat × Bool) :=
  if stop then some (0,true)
  else (snapshot x h).map fun u => (u.2.tag,ended u.2)

/-- Test all trial sizes from zero upwards. Only a successful trial
is needed. The result on an incomplete trial is unused below. -/
def update (x : Row) (h : Nat) (stop : Bool) := (trial x h stop).getD (0,false)

/-- Time between observations is fixed. No counter or absolute
address is retained by the observer. -/
def sticky (x : Row) (h : Nat) : Nat → Bool
  | 0 => false
  | n+1 => (update (frame x (64*n)) h (sticky x h n)).2

def report (x : Row) (h n : Nat) :=
  (update (frame x (64*n)) h (sticky x h n)).1

private theorem persists (m : Table) (s : State) (e : ended s=true) :
    (Mask.step m s).tag=0 ∧ ended (Mask.step m s)=true := by
  have p := Mask.step_bounds m s
  rw [State.tag_eq_zero,ended,decide_eq_true_eq]
  rw [ended,decide_eq_true_eq] at e
  omega

private theorem fresh (m : Table) (s : State) (e : ended s=false) :
    -1≤(Mask.step m s).b ∨ -1≤(Mask.step m s).c := by
  have p := Mask.step_bounds m s
  rw [ended,decide_eq_false_iff_not] at e
  omega

variable (m : Table) (s : State) (h : Nat)

/-- Every command reports the true pair of flags. After the read
the one retained bit states exactly whether both amounts are negative. -/
theorem sticky_result (e : (bits m s).length≤h) (n : Nat) :
    let u := Mask.atTime m s n
    trial (frame (install m s) (64*n)) h (sticky (install m s) h n)=some (u.tag,ended u) := by
  dsimp only
  induction n with
  | zero =>
    have b := back_short m s
    have l := long (anchor m s)
    rw [sticky,trial,if_neg (by decide),snapshot_at m s h _ (by omega),if_pos e]
    rfl
  | succ n ih =>
    rw [sticky,update,ih]
    dsimp only [Option.getD]
    by_cases z : ended (Mask.atTime m s n)=true
    · obtain ⟨g,f⟩ := persists m _ z
      rw [trial,if_pos z,Int.natCast_succ,Mask.atTime_succ,g,f]
    have u : -1≤(Mask.atTime m s ↑(n+1:Nat)).b ∨ -1≤(Mask.atTime m s ↑(n+1:Nat)).c := by
      rw [Int.natCast_succ,Mask.atTime_succ]
      exact fresh m _ (Bool.eq_false_iff.mpr z)
    rw [trial,if_neg z,snapshot_live m s h _ e u]
    rfl

theorem report_exact (e : (bits m s).length≤h) (n : Nat) :
    report (install m s) h n=(Mask.atTime m s n).tag := by
  rw [report,update,sticky_result m s h e]
  rfl

/-- Every trial below the required size fails, so the record
length need not be known in advance. -/
theorem retry (e : h<(bits m s).length) (n : Nat) :
    trial (frame (install m s) (64*n)) h false=none := by
  rw [trial,if_neg (by decide),snapshot,fields_at,if_neg (by omega)]
  rfl

/-- A single input-dependent moving suffix works at every date. -/
theorem trial_local (e : (bits m s).length≤h) (n : Nat) (stop : Bool) {x : Row}
    (a : ∀ i≥ -(↑(reach h (rank (anchor m s))):Int),
      frame (install m s) (64*n) i=x i) :
    trial (frame (install m s) (64*n)) h stop=trial x h stop := by
  have f := fields_at m s h n
  rw [if_pos e] at f
  rw [trial,trial,snapshot_local f a]

end Rule30.Double.Depth.Signed
