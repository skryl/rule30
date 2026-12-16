import Rule30.ForwardLoomBraidScanPeriod

/-! A single Rule 30 orbit emits the sliding windows of one Rule 110
update. The values lie on a spacetime line, not one simultaneous row.
The theorem does not supply those values as a second input stream. -/
namespace Rule30.ForwardLoom.Braid.Scan

def stream (w : Nat → Bool) : Plan := ⟨fun _ => .scan,fun k => w (k+3)⟩
def board (w : Nat → Bool) (e : Row) := (stream w).seed (w 0) (w 1) (w 2) e
def patch (w : Nat → Bool) (n : Nat) := (stream w).finite (w 0) (w 1) (w 2) n

theorem pin (w : Nat → Bool) (k : Nat) : (stream w).pin (w 2) k=w (k+2) := by
  cases k <;> rfl

theorem pair (w : Nat → Bool) (k : Nat) :
    (stream w).core (w 0) (w 1) (w 2) k=(w k,w (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Plan.core,ih,pin]
    rfl

theorem window (w : Nat → Bool) (e : Row) (k : Nat) :
    run (board w e) (15*k) (site k+6)=w k ∧
    run (board w e) (15*k) (site k+3)=w (k+1) ∧
    run (board w e) (15*k) (site k)=w (k+2) := by
  have h := (stream w).observe (w 0) (w 1) (w 2) e k
  simpa only [board,pair,pin] using h

theorem fullRow (w : Nat → Bool) (e : Row) (k : Nat) :
    run (board w e) (15*k+11) (site k-1)=rule110 (w k) (w (k+1)) (w (k+2)) := by
  have h := (stream w).runScan (w 0) (w 1) (w 2) e k rfl
  simpa only [board,pair,pin] using h

theorem finiteRow (w : Nat → Bool) {k n : Nat} (h : k<n) :
    run (patch w n) (15*k+11) (site k-1)=rule110 (w k) (w (k+1)) (w (k+2)) := by
  have r := (stream w).finiteRead (w 0) (w 1) (w 2) h rfl
  simpa only [patch,pair,pin] using r

theorem exterior (w : Nat → Bool) (e : Row) (j : Int) (l : 7≤j) : board w e j=e j := by
  rw [board,Plan.seed,if_neg (by omega),if_neg (by omega)]

theorem periodic {w : Nat → Bool} {s n : Nat} (a : 0<s)
    (h : ∀k,n≤k → w (k+s)=w k) : Periodic (stream w) n s := by
  refine ⟨a,fun k g => ⟨rfl,?_⟩⟩
  change w (k+s+3)=w (k+3)
  rw [show k+s+3=k+3+s by omega,h _ (by omega)]

theorem periodicTail {w : Nat → Bool} {s n : Nat} (a : 0<s)
    (h : ∀k,n≤k → w (k+s)=w k) :
    ∃u r : Nat,0<r ∧ u+r≤24*(n+s)+2^(30*(n+s)) ∧
      ∀e : Row,∀j : Int,j≤ -1-↑u → board w e (j-r)=board w e j := by
  obtain ⟨u,r,p,b,f⟩ := (periodic a h).west
  exact ⟨u,r,p,b,f _ _ _⟩

end Rule30.ForwardLoom.Braid.Scan
