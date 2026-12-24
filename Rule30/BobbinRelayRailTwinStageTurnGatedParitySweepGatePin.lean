import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGate

/-!
A constructive loader for arbitrarily many literal bits with independent drive traces and reading times.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def invert (x : Tape) (q : Nat) : Tape :=
  fun i => if i=q then !(x i) else x i

/-- Set a chosen bit at the end of its prescribed trace by modifying
at most the initial bit on that very ray. -/
def pin (x : Tape) (q : Nat) (t : Trace) (b : Bool) :=
  if fillTrace t x q=b then x else invert x q

theorem altered (x : Tape) (q : Nat) : Split (invert x q) x q := by
  refine ⟨fun i e => if_neg (by omega),?_⟩
  rw [invert,if_pos rfl]
  cases x q <;> decide

theorem precise (x : Tape) (q : Nat) (t : Trace) (b : Bool) :
    fillTrace t (pin x q t b) q=b := by
  rw [pin]
  split
  · assumption
  next e =>
    have h := ((altered x q).walk t).head
    generalize fillTrace t (invert x q) q=u at *
    generalize fillTrace t x q=v at *
    cases u <;> cases v <;> cases b <;> first | rfl | contradiction

theorem aside (x : Tape) (q : Nat) (t : Trace) (b : Bool) (r : Nat) (l : r≠q) :
    pin x q t b r=x r := by
  rw [pin]
  split
  · rfl
  exact if_neg l

/-- Fill the requested coordinates in increasing order. Their dates
and reference traces may be completely different. -/
def prepare (x : Tape) (a : Nat) (timing : Nat → Trace) (v : Tape) : Nat → Tape
  | 0 => x
  | n+1 => pin (prepare x a timing v n) (a+n) (timing n) (v n)

theorem unchanged (x : Tape) (a : Nat) (timing : Nat → Trace) (v : Tape)
    (n i : Nat) (l : i<a ∨ a+n≤i) : prepare x a timing v n i=x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prepare,aside _ _ _ _ _ (by omega),ih (by omega)]

theorem delivered (x : Tape) (a : Nat) (timing : Nat → Trace) (v : Tape)
    (n i : Nat) (l : i<n) :
    fillTrace (timing i) (prepare x a timing v n) (a+i)=v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prepare]
    by_cases e : i=n
    · rw [e,precise]
    have u (j : Nat) (k : j<a+n) :=
      aside (prepare x a timing v n) (a+n) (timing n) (v n) j (by omega)
    rw [fillLocalMany u _ _ (by omega),ih (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
