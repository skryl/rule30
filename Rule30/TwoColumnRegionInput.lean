import Rule30.TwoColumnRegionStep

/-! A terminating compiler for any certified ranking. The recursion
depth is bounded by the entry rank even on a nonhalting input. -/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}
variable {r : Rank m}

def budget (m : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,b => Transfer.cutoff m b + budget m n (capacity m b)

theorem bound (o : Plan p r) (a : First.atStep p s h) (v : covers s b)
    (w : r s.pc<n) : h<budget m n b := by
  induction n generalizing h s b with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,l,e,f,g⟩ := pass o a v
    rw [budget]
    by_cases u : t=h
    · omega
    have := ih (Height.drop a l) f (by have := g (by omega);omega)
    omega

def limit (r : Rank m) (q : Label m) (b : Nat) := budget m (r q+1) b

theorem cutoff (o : Plan p r) (a : First.atStep p s h) (v : covers s b) :
    h<limit r s.pc b := bound o a v (Nat.lt_succ_self _)

theorem decision (o : Plan p r) (v : covers s b) :
    decides p s (limit r s.pc b)=true ↔ Halts (step p) (stopped p) s := by
  rw [decides,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  rintro ⟨i,u⟩
  obtain ⟨j,_,w⟩ := (First.early p s i).mpr ⟨i,Nat.le_refl _,u⟩
  exact ⟨j,List.mem_range.mpr (cutoff o w v),w.1⟩

variable (p : Table m) (r : Rank m) (free : Sheet.Mask m) (s : State m) (b : Nat)

def text := Sheet.data (Sheet.deck p free s b) (limit r s.pc b)
def row := Stream.encode.row (text p r free s b)

variable {p r s b}

theorem prepared (o : Plan p r) (v : covers s b) :
    Sheet.matchesAt p s (Sheet.deck p free s b) (limit r s.pc b) :=
  Sheet.solve v (fun _ a => cutoff o a v) free

theorem start (o : Plan p r) (v : covers s b) :
    (Sheet.simulation p).Rel s (row p r free s b) :=
  Sheet.launch (prepared free o v)

theorem correct (o : Plan p r) (v : covers s b) :
    Halts (step p) (stopped p) s ↔ detector.eventually (row p r free s b) :=
  (Sheet.simulation p).correct (start free o v)

theorem report (o : Plan p r) (v : covers s b) (h : Nat) :
    let tick := Sheet.clock (Sheet.deck p free s b)
    (∃ t, tick h≤t ∧ t<tick (h+1) ∧ detector.fires (run (row p r free s b) t)) ↔
      First.atStep p s h := Sheet.stage (prepared free o v) h

theorem width (p : Table m) (r : Rank m) (s : State m) (b : Nat) :
    (Stream.encode.data (text p r free s b)).length≤
      52*(limit r s.pc b+Sheet.choices free*(b*b))+1 :=
  Sheet.width p free s b _

end Rule30.Two.Column.Path.Region
