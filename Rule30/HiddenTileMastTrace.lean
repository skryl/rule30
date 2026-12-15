import Rule30.HiddenTileMastLatch

/-! A finite entry certificate. Zero denotes failure. Otherwise the
result minus one is the entire nonnegative part of the actual row.
Every step verifies the western clock condition and detector silence. -/
namespace Rule30.HiddenTile.Mast
open Acorn (Reads packed)

def Exact (x : Row) (t z : Nat) :=
  West x (t%14) ∧ ∀ w, Reads x w z

def ok (t z : Nat) : Bool :=
  let p := t%14
  ((clock p || z.testBit 0)==(clock p || shield p)) && !probe 19 z

def trace (t z : Nat) : Nat → Nat
  | 0 => z+1
  | n+1 =>
    let j := trace t z n
    if j != 0 && ok (t+n) (j-1) then packed (clock ((t+n)%14)) (j-1)+1 else 0

theorem trace_add (t z i j : Nat) :
    trace t z (i+j)=if trace t z i=0 then 0 else trace (t+i) (trace t z i-1) j := by
  induction j with
  | zero =>
    rw [Nat.add_zero,trace]
    split <;> omega
  | succ j ih =>
    rw [←Nat.add_assoc,trace,ih]
    by_cases g : trace t z i=0
    · simp [g]
    rw [if_neg g,if_neg g,trace]
    rw [Nat.add_assoc]

/-- Check groups of 140 ticks to keep the kernel stack bounded. -/
def groups (t z : Nat) : Nat → Nat
  | 0 => z+1
  | n+1 =>
    let k := groups t z n
    if k=0 then 0 else trace (t+140*n) (k-1) 140

def checked (t z n : Nat) :=
  let k := groups t z (n/140)
  if k=0 then 0 else trace (t+140*(n/140)) (k-1) (n%140)

theorem checked_eq (t z n : Nat) : checked t z n=trace t z n := by
  have a (k : Nat) : groups t z k=trace t z (140*k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [groups,ih,Nat.mul_succ,trace_add]
  rw [checked,a,←trace_add,Nat.div_add_mod]

def pass (b : Bool) (t z n : Nat) : Bool :=
  let k := checked t z n
  k != 0 && ((t+n)%14==0) && member b 0 ((k-1)%2^width b)

def flip (x : Row) (j i : Int) := if i=j then !(x i) else x i

def altered (x : Row) (d j : Nat) := flip (run x d) j

def veto (z d j n : Nat) : Bool :=
  let k := checked 0 z d
  k != 0 && pass false d ((k-1) ^^^ 2^j) n

variable {x : Row} {t z n d j : Nat} {b : Bool}

theorem installed (z : Nat) : Exact (row z) 0 z :=
  ⟨row.western z,row.reads z⟩

theorem Exact.next (a : Exact x t z) (h : ok t z=true) :
    Exact (step x) (t+1) (packed (clock (t%14)) z) ∧ ¬detector.fires x := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  have e := h.1
  rw [←a.2 1 0 (by decide)] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show (t+1)%14=(t%14+1)%14 by omega]
    exact a.1.next (by omega) e
  · intro w
    rw [←a.1.pin]
    exact (a.2 (w+1)).next
  intro g
  have f := (test (a.2 24) (by decide : 5+19≤24)).mpr (mark.mp g)
  exact Bool.false_ne_true (h.2.symm.trans f)

theorem Exact.traceRun (a : Exact x t z) (h : trace t z n≠0) :
    (∀ i,i<n → ¬detector.fires (run x i)) ∧
    Exact (run x n) (t+n) (trace t z n-1) := by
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

theorem Exact.accept (a : Exact x t z) (h : pass b t z n=true) :
    Stored b x n := by
  simp only [pass,checked_eq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨g,e⟩ := a.traceRun h.1.1
  rw [Exact,h.1.2] at e
  refine ⟨g,e.1,?_⟩
  rw [(e.2 _).value]
  exact h.2

theorem Exact.change (a : Exact x t z) (j : Nat) :
    Exact (flip x j) t (z ^^^ 2^j) := by
  constructor
  · intro i
    rw [flip,if_neg (by omega),a.1]
  intro w i hi
  rw [flip,a.2 w i hi,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=j
  · simp [h]
  simp [h,Ne.symm h];omega

theorem suppressed (h : veto z d j n=true) :
    (∀ i,i<d → ¬detector.fires (run (row z) i)) ∧ Stored false (altered (row z) d j) n := by
  simp only [veto,checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨g,e⟩ := (installed z).traceRun h.1
  rw [Nat.zero_add] at e
  exact ⟨g,(e.change j).accept h.2⟩

end Rule30.HiddenTile.Mast
