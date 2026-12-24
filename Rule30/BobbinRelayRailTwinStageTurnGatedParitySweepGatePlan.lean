import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateEarly

/-!
Two disjoint five-cell fields per slot. Space the width mark far enough from every possible natural first mismatch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- n is input width and k the number of programmable two-tick slots.
The first k slots fit below the mark on every miss. -/
def rank (n k : Nat) := n+10*k
def size (n k : Nat) := extent (rank n k+2)
def mark (n k : Nat) := tap (rank n k+1)
def rounds (n k : Nat) (p : Bool) := bias (size n k)+62+p.toNat

def index (s : Nat) (p : Bool) (j : Nat) := 10*s+5*p.toNat+j
def branch (v : Nat) := decide (5≤v%10)
def timing (n k v : Nat) : Trace :=
  List.replicate (50+block (mark n k)+2*(v/10)) cold ++ script (rounds n k (branch v))

/-- Two words of five cells at each slot, one for each possible payment.
Only the capacity and the literal words enter this table. -/
def panel (n k : Nat) (data : Tape) :=
  prepare (invert plate (mark n k)) (mark n k+1) (timing n k) data (10*k)

def row (n k i j : Nat) (c : Bool) (data : Tape) :=
  fit (size n k) (2*i) j c (panel n k data)

def reference (n k i j : Nat) (c : Bool) :=
  seedAt (rank n k+1) i j (rank n k) c

def charge (n k i j : Nat) := Sweep.total (rank n k+1) i j

theorem cells {s i : Nat} (p : Bool) (l : i<5) :
    index s p i/10=s ∧ index s p i%5=i ∧ branch (index s p i)=p := by
  cases p <;> simp [branch,index] <;> omega

theorem layout (n k s : Nat) (p : Bool) (i : Nat) (l : i<5) :
    timing n k (index s p i)=
      List.replicate (50+block (mark n k)+2*s) cold ++ script (rounds n k p) := by
  rw [timing,(cells p l).1,(cells p l).2.2]

theorem guard (n k : Nat) (data : Tape) (q : Nat) (e : q≤mark n k) :
    panel n k data q=invert plate (mark n k) q :=
  unchanged _ _ _ _ _ _ (Or.inl (by omega))

theorem outside (n k : Nat) (data : Tape) (q : Nat) (e : mark n k+1+10*k≤q) :
    panel n k data q=plate q := by
  rw [panel,unchanged _ _ _ _ _ _ (Or.inr e),invert,if_neg (by omega)]

theorem spacing (n k : Nat) : tap n+10*k<mark n k := by
  have t (d : Nat) : tap n+d≤tap (n+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have a := rising (n+d)
      rw [←Nat.add_assoc,←Nat.add_assoc]
      omega
  exact Nat.lt_of_le_of_lt (t (10*k)) (rising (rank n k))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
