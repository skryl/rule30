import Rule30.HiddenTileReedPeriod
import Rule30.HiddenTileMastTrace

/-! Check the first readout, the memory bit and the rearming
interval on the actual orbit. The ordinary Mast invariant takes
over after the pulse. -/
namespace Rule30.HiddenTile.Reed
open Acorn (Reads packed)
open Mast (detector probe test mark altered Stored)

def Exact (x : Row) (t z : Nat) := West x t ∧ ∀ w, Reads x w z

def early (r : Bool) (t : Nat) : Bool :=
  r && decide (275≤t) && decide (t≤4111) && (t%14==9)

def sample (t : Nat) : Bool := decide (700≤t) && decide (t≤4102) && (t%14==0)

def Seen (r : Bool) (t : Nat) (x : Row) :=
  (detector.fires x ↔ early r t=true) ∧ (sample t=true → x 0=r)

def ok (r : Bool) (t z : Nat) : Bool :=
  ((clock t || z.testBit 0)==(clock t || shield t)) &&
    (probe 19 z==early r t) && (!sample t || (z.testBit 0==r))

def trace (r : Bool) (t z : Nat) : Nat → Nat
  | 0 => z+1
  | n+1 =>
    let j := trace r t z n
    if j != 0 && ok r (t+n) (j-1) then packed (clock (t+n)) (j-1)+1 else 0

theorem trace_add (r : Bool) (t z i j : Nat) :
    trace r t z (i+j)=if trace r t z i=0 then 0 else trace r (t+i) (trace r t z i-1) j := by
  induction j with
  | zero =>
    rw [Nat.add_zero,trace]
    split <;> omega
  | succ j ih =>
    rw [←Nat.add_assoc,trace,ih]
    by_cases g : trace r t z i=0
    · simp [g]
    rw [if_neg g,if_neg g,trace]
    rw [Nat.add_assoc]

/-- Check groups of 140 ticks to keep the kernel stack bounded. -/
def groups (r : Bool) (t z : Nat) : Nat → Nat
  | 0 => z+1
  | n+1 =>
    let k := groups r t z n
    if k=0 then 0 else trace r (t+140*n) (k-1) 140

def checked (r : Bool) (t z n : Nat) :=
  let k := groups r t z (n/140)
  if k=0 then 0 else trace r (t+140*(n/140)) (k-1) (n%140)

theorem checked_eq (r : Bool) (t z n : Nat) : checked r t z n=trace r t z n := by
  have a (k : Nat) : groups r t z k=trace r t z (140*k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [groups,ih,Nat.mul_succ,trace_add]
  rw [checked,a,←trace_add,Nat.div_add_mod]

def pass (r b : Bool) (t z n : Nat) : Bool :=
  let k := checked r t z (4225-t)
  k != 0 && Mast.pass b 0 (k-1) n

def veto (r : Bool) (z d j n : Nat) : Bool :=
  let k := checked r 0 z d
  k != 0 && pass r false d ((k-1) ^^^ 2^j) n

def Transcript (r b : Bool) (x : Row) (t n : Nat) :=
  (∀ i,i<4225-t → Seen r (t+i) (run x i)) ∧ Stored b (run x (4225-t)) n

variable {x : Row} {t z n d j : Nat} {r b : Bool}

theorem installed (z : Nat) : Exact (row z) 0 z :=
  ⟨row.western z,row.reads z⟩

theorem Exact.next (a : Exact x t z) (h : ok r t z=true) :
    Exact (step x) (t+1) (packed (clock t) z) ∧ Seen r t x := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at h
  have e := h.1.1
  rw [←a.2 1 0 (by decide)] at e
  refine ⟨⟨a.1.next e,?_⟩,?_,?_⟩
  · intro w
    rw [←a.1.pin]
    exact (a.2 (w+1)).next
  · rw [mark,←test (a.2 24) (by decide : 5+19≤24),h.1.2]
  intro g
  rw [show x 0=z.testBit 0 from a.2 1 0 (by decide)]
  exact h.2.resolve_left (by rw [g];decide)

theorem Exact.traceRun (a : Exact x t z) (h : trace r t z n≠0) :
    (∀ i,i<n → Seen r (t+i) (run x i)) ∧
    Exact (run x n) (t+n) (trace r t z n-1) := by
  induction n with
  | zero => exact ⟨by intro i hi;omega,a⟩
  | succ n ih =>
    rw [trace] at h ⊢
    split at h
    · rename_i u
      rw [if_pos u,Nat.add_sub_cancel]
      simp only [Bool.and_eq_true,bne_iff_ne] at u
      obtain ⟨g,e⟩ := ih u.1
      obtain ⟨r,v⟩ := e.next u.2
      refine ⟨?_,r⟩
      intro i hi
      by_cases l : i<n
      · exact g _ l
      rw [show i=n by omega]
      exact v
    contradiction

theorem Exact.accept (a : Exact x t z) (l : t≤4225) (h : pass r b t z n=true) :
    Transcript r b x t n := by
  simp only [pass,checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨g,e⟩ := a.traceRun h.1
  rw [show t+(4225-t)=4225 by omega] at e
  exact ⟨g,Mast.Exact.accept ⟨e.1.restored,e.2⟩ h.2⟩

theorem Exact.change (a : Exact x t z) (j : Nat) :
    Exact (Mast.flip x j) t (z ^^^ 2^j) := by
  constructor
  · intro i
    rw [Mast.flip,if_neg (by omega),a.1]
  intro w i hi
  rw [Mast.flip,a.2 w i hi,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=j
  · simp [h]
  simp [h,Ne.symm h];omega

theorem suppressed (l : d≤4225) (h : veto r z d j n=true) :
    (∀ i,i<d → Seen r i (run (row z) i)) ∧ Transcript r false (altered (row z) d j) d n := by
  simp only [veto,checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨g,e⟩ := (installed z).traceRun h.1
  simp only [Nat.zero_add] at g e
  exact ⟨g,(e.change j).accept l h.2⟩

end Rule30.HiddenTile.Reed
