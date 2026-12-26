import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayTable

/-! The operands for a newly appended entry use two new
initial pins. Their adjustments align with the launch
time. All preceding addresses, entries and dates are
preserved, including the decision and the launch time
of this entry. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x y : Row} {i j o : Int} {n t : Nat}

theorem dateEq (h : Shared o y x) (l : o≤site i n+1) :
    date y j i t n=date x j i t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [siteNext] at l
    rw [date,date,ih (by omega)]
    dsimp only [Flow.wait]
    rw [Flow.equalSearch h (by omega)]

theorem waitEq (h : Shared o y x) (l : o≤site i n+1) :
    wait y j i t n=wait x j i t n := by
  rw [wait,wait,dateEq h l,Flow.wait,Flow.wait,Flow.equalSearch h l]

theorem sourceEq (h : Shared o y x) (l : o≤site i n) :
    output y j i t n=output x j i t n := by
  unfold output state port
  rw [dateEq h (by omega),h.after _ _ l]

theorem stateEq (h : Shared o y x) (l : o≤site i n-3) :
    state y j i t n=state x j i t n := by
  rw [state,state,dateEq h (by omega),port,port,h.after _ _ (by omega),
    h.after _ _ (by omega),h.after _ _ (by omega),h.after _ _ (by omega)]

theorem entryEq (h : Shared o y x) (l : o≤site i n-3) :
    entry y j i t n=entry x j i t n := by
  dsimp only [entry]
  rw [stateEq h l,waitEq h (by omega)]

def tune (x : Row) (i : Int) (t : Nat) (b : Bool) :=
  if right x t i=b then x else Flow.change x i

theorem exterior (x : Row) (i : Int) (t : Nat) (b : Bool) (k : Int)
    (l : k≠i) : tune x i t b k=x k := by
  rw [tune];split
  · rfl
  rw [Flow.change,if_neg l]

theorem align (x : Row) (i : Int) (t : Nat) (b : Bool) :
    right (tune x i t b) t i=b := by
  rw [tune]
  split
  · assumption
  next h =>
    have v := Switch.Register.flip (Flow.eastern x i) t
    rw [Flow.oppositeAt] at v
    exact (show ∀a b c d : Bool,(a ^^ b)=(!c ^^ c) → b≠d → a=d by decide) _ _ _ _ v h

def both (x : Row) (i : Int) (t : Nat) (p : Bool × Bool) :=
  tune (tune x (i-2) t p.1) (i-3) t p.2

theorem outside (x : Row) (i : Int) (t : Nat) (p : Bool × Bool)
    (k : Int) (g : k≠i-2) (h : k≠i-3) : both x i t p k=x k := by
  rw [both,exterior _ _ _ _ _ h,exterior _ _ _ _ _ g]

theorem preserved (x : Row) (i : Int) (t : Nat) (p : Bool × Bool) :
    Shared (i-1) (both x i t p) x := fun k l => outside x i t p k (by omega) (by omega)

theorem loaded (x : Row) (i : Int) (t : Nat) (p : Bool × Bool) :
    port (both x i t p) i t=⟨right x t i,right x t (i-1),p.1,p.2⟩ := by
  have q := preserved x i t p
  have r : Shared (i-2) (both x i t p) (tune x (i-2) t p.1) :=
    fun k l => exterior _ _ _ _ _ (by omega)
  rw [port,q.after t i (by omega),q.after t (i-1) (by omega),r.after t (i-2) (by omega),
    align,both,align]

def assign (x : Row) (j i : Int) (t n : Nat) (v : Table) :=
  both x (site i n) (date x j i t n) (encode (wait x j i t n) (state x j i t n).a v)

theorem eastern (x : Row) (j i : Int) (t n : Nat) (v : Table) :
    Shared (site i n-1) (assign x j i t n v) x := preserved _ _ _ _

theorem assigned (x : Row) (j i : Int) (t n : Nat) (v : Table) :
    entry (assign x j i t n v) j i t n=v := by
  have g := eastern x j i t n v
  dsimp only [entry]
  rw [waitEq g (by omega),state,dateEq g (by omega),assign,loaded]
  exact exactPair _ _ _

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
