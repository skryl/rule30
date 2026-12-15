import Rule30.DoublePortProbe

/-!
The signed fields give a finite precision sufficient to resolve every
launch up to and including the first time both amounts are negative.
Only a moving suffix is read. The row may have an unknown extent.
-/
namespace Rule30.Double.Depth.Signed
open Ruler
open Mask (Table)

/-- The least k such that 32·2^k exceeds max(B,C)+1. -/
def rank (s : State) := ((max s.b s.c+1).toNat/16).log2
def horizon (s : State) := 64*2^rank s

theorem long (s : State) : 64≤horizon s :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

variable (m : Table) (s : State)

private theorem decreases (n : Nat) :
    (Mask.atTime m s n).b≤s.b ∧ (Mask.atTime m s n).c≤s.c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,Mask.atTime_succ]
    have := Mask.step_bounds m (Mask.atTime m s n)
    omega

/-- At the first possible alias both registers are already below −1. -/
theorem late (n : Nat) (a : horizon s≤n) :
    (Mask.atTime m s n).b< -1 ∧ (Mask.atTime m s n).c< -1 := by
  let v := max s.b s.c
  have b : s.b≤v := by unfold v;omega
  have c : s.c≤v := by unfold v;omega
  have bound : (v+1).toNat/32<2^rank s := by
    have a : (v+1).toNat/16<2^(rank s+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at a
    omega
  have g := decreases m (Mask.atTime m s ↑(horizon s)) (n-horizon s)
  rw [Mask.atTime_add,← Int.natCast_add,Nat.add_sub_of_le a,
    show (↑(horizon s):Int)=32*(2*↑(2^rank s:Nat)) by unfold horizon;omega,
    Mask.atTime_block] at g
  dsimp only at g
  omega

def fields (x : Row) (h : Nat) := fetch (frame x (64*wait x)) h

def restore (x : Row) (h : Nat) (u : Table × State) :=
  let d := 64*wait x
  let k := rank u.2
  let r := d+align (frame x d) (budget h) 4096 k
  (u.1,Mask.atTime u.1 u.2 ((-↑(r/64))%↑(horizon u.2)))

/-- Try h bits. On a successful parse, the fields choose the precision. -/
def snapshot (x : Row) (h : Nat) := (fields x h).map (restore x h)

theorem fields_at (h n : Nat) :
    fields (frame (install m s) (64*n)) h =
      if (bits m s).length≤h then some (m,anchor m s) else none := by
  rw [install,← add,← Nat.mul_add,fields,← add,fetch_aligned]
  exact wait_dvd _ _ (initial m s) _

theorem fields_local {x y : Row} {h : Nat} (a : ∀ i≥ -(↑(budget h):Int), x i=y i) :
    fields x h=fields y h := by
  rw [fields,fields,wait_same a (by omega),fetch_local (Ruler.same a _)]

theorem snapshot_local {x y : Row} {h : Nat} {u : Table × State}
    (e : fields x h=some u)
    (a : ∀ i≥ -(↑(reach h (rank u.2)):Int), x i=y i) :
    snapshot x h=snapshot y h := by
  have g := Ruler.same a (64*wait y)
  have b := align_same g (budget h) 4096 (rank u.2) (by unfold reach;omega)
  have c := fields_local (h:=h) (x:=x) (y:=y) (fun i l => a i (by unfold reach;omega))
  rw [snapshot,snapshot,← c,e]
  dsimp only [Option.map]
  rw [restore,restore,wait_same a (by omega),b]

private theorem measured (h n : Nat) (e : (bits m s).length≤h)
    (short : n<horizon (anchor m s)) :
    restore (frame (master m s) (64*n)) h (m,anchor m s)=
      (m,Mask.atTime m (anchor m s) n) := by
  let d := 64*wait (frame (master m s) (64*n))
  let t := 64*n+d
  have a : 4096 ∣ t := wait_dvd _ _ (initial m s) n
  have u : Meter (master m s) (budget h) := meter (ready m (low m s)) rfl rfl _ e
  have b := aligned u (by decide : 0<4096) (Nat.dvd_refl _) t (rank (anchor m s)) a
  unfold t at b
  rw [Nat.add_assoc] at b
  dsimp only [restore,horizon]
  rw [← add,epoch_eq n _ _ short b]

theorem snapshot_at (h n : Nat) (short : back m s+n<horizon (anchor m s)) :
    snapshot (frame (install m s) (64*n)) h =
      if (bits m s).length≤h then some (m,Mask.atTime m s n) else none := by
  rw [snapshot,fields_at]
  split
  · rename_i e
    dsimp only [Option.map]
    rw [install,← add,← Nat.mul_add,measured m s h _ e short,Int.natCast_add,
      ← Mask.atTime_add,forward]
  rfl

theorem over (n : Nat) (l : horizon (anchor m s)≤back m s+n) :
    (Mask.atTime m s n).b< -1 ∧ (Mask.atTime m s n).c< -1 := by
  have e := late m (anchor m s) _ l
  rw [Int.natCast_add,← Mask.atTime_add,forward] at e
  exact e

/-- A single variable-size suffix recovers both full amounts whenever
at least one amount is still nonnegative or has just reached −1. -/
theorem snapshot_live (h n : Nat) (e : (bits m s).length≤h)
    (alive : -1≤(Mask.atTime m s n).b ∨ -1≤(Mask.atTime m s n).c) :
    snapshot (frame (install m s) (64*n)) h=some (m,Mask.atTime m s n) := by
  rw [snapshot_at,if_pos e]
  exact Nat.lt_of_not_ge (fun l => by have := over m s n l; omega)

end Rule30.Double.Depth.Signed
