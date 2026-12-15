import Rule30.TwoRayStoredStep

/-!
One external observation algorithm. Its step depends only on the
marker phase. The label count, table, active label, zero result and
data bits are all read from that orbit. At each step the original
program is again present immediately before the one-hot instruction
pointer, even if the data portion has grown.
-/
namespace Rule30.Two.Ray.Stored
open Arithmetic
open Transit.Post (ray)

def withTable {m : Nat} (p : Table m) (t : Nat) :=
  Hunt.candidate t (wire p t) (width p t)

def advance (t : Nat) :=
  let w := memory (bank t)
  let m := Odometer.first w (2*t)
  withTable (ROM.decode w m) t

/-- The observation is meaningful at instruction dates. -/
def halt (t : Nat) := bank t (ray 6)

variable {m : Nat} {p : Table m} {c : State m} {t : Nat}

theorem progress (t : Nat) : t+14<advance t := by
  have f {k : Nat} (q : Table k) : t+14<withTable q t := by
    obtain ⟨a,b,d,_⟩ := Hunt.times t (wire q t) (width q t)
    exact Nat.lt_trans a (Nat.lt_trans b d)
  exact f _

theorem Ready.dispatch (h : Ready p c t) : advance t=withTable p t := by
  unfold advance
  dsimp only
  rw [h.header,h.table]

theorem Ready.advance (h : Ready p c t) : Ready p (step p c) (Stored.advance t) := by
  rw [h.dispatch,withTable,wired h,width_eq h]
  exact Hunt.match_prefix _ _ _

theorem trajectory (h : Ready p c t) (n : Nat) :
    Ready p (iterateSource (step p) c n) (iterateSource advance t n) := by
  induction n generalizing c t with
  | zero => exact h
  | succ n ih => exact ih h.advance

def boot (p : Table m) (c : State m) := sync 0 (insert p (code p c)) (room c)

theorem init (p : Table m) (c : State m) : Ready p c (boot p c) := by
  have h := (lock 0 (insert p (code p c)) (room c)).2
  rw [Nat.zero_add] at h
  exact h

theorem stored (p : Table m) (c : State m) (n : Nat) :
    let u := bank (iterateSource advance (boot p c) n)
    ROM.decode (memory u) m=p ∧ pc u m=(iterateSource (step p) c n).pc :=
  ⟨(trajectory (init p c) n).table,(trajectory (init p c) n).label⟩

theorem correct (p : Table m) (c : State m) :
    Halts (step p) (stopped p) c ↔ ∃ n, halt (iterateSource advance (boot p c) n)=true :=
  exists_congr fun n => (trajectory (init p c) n).halt.symm

/-- At every instruction either choice of the physical selector can
be exercised by changing only the tested site in a comparison copy. -/
theorem causal (p : Table m) (c : State m) (n : Nat) :
    let z := bank (iterateSource advance (boot p c) n)
    let u := iterateSource (step p) c n
    ∃ w : Row, (∀ j, w j≠z j ↔ j=(if selects (p u.pc) then 11 else 7)) ∧
      answer w=(!answer z) :=
  (trajectory (init p c) n).gate.toggle

/-- A single record cannot be two different machines, even if their
table sizes were unknown to the observer. -/
theorem size_unique {k : Nat} {q : Table k} {s : State k}
    (h : Ready p c t) (g : Ready q s t) : m=k := h.header.symm.trans g.header

theorem unique {q : Table m} {s : State m}
    (h : Ready p c t) (g : Ready q s t) : p=q ∧ c=s := by
  have d (x : Bool) : count c x=count s x := by
    have no {a b : State m} {f r : Table m}
        (u : Ready f a t) (v : Ready r b t) : count a x≤count b x := by
      apply Classical.byContradiction
      intro e
      have c₁ := (u.bit x (by omega : count b x≤count a x)).trans (decide_eq_true (by omega))
      have c₂ := (v.bit x (Nat.le_refl _)).trans (decide_eq_false (Nat.lt_irrefl _))
      exact Bool.noConfusion (c₁.symm.trans c₂)
    exact Nat.le_antisymm (no h g) (no g h)
  have a : c.x=s.x := d true
  have b : c.y=s.y := d false
  have v := h.label.symm.trans g.label
  exact ⟨h.table.symm.trans g.table,by cases c; cases s; simp_all⟩

end Rule30.Two.Ray.Stored
