import Rule30.TwoColumnRegionFive

/-! The whole ranking certificate is checkable using only a finite
control table. Two representative configurations at each label
realize every possible successor. -/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}
variable {r : Rank m}

def next (p : Table m) (q : Label m) (i : Nat) := (step p ⟨q,i,i⟩).pc

theorem exits_two (p : Table m) (s : State m) :
    (step p s).pc=next p s.pc 0 ∨ (step p s).pc=next p s.pc 1 := by
  cases g : p s.pc <;> by_cases x : s.x=0 <;> by_cases y : s.y=0 <;>
    simp [next,step,g,x,y]

def test (p : Table m) (f : Label m → Label m → Bool) :=
  (Paths.labels m).all (fun q => f q (next p q 0) && f q (next p q 1))

theorem tests (p : Table m) (f : Label m → Label m → Bool) :
    test p f=true ↔ ∀ s, f s.pc (step p s).pc=true := by
  simp only [test,List.all_eq_true,Bool.and_eq_true]
  constructor
  · intro h s
    obtain ⟨a,b⟩ := h s.pc (Pool.label_mem _)
    rcases exits_two p s with t|t <;> rw [t] <;> assumption
  intro h q _
  exact ⟨h ⟨q,0,0⟩,h ⟨q,1,1⟩⟩

def sink (p : Table m) := test p (fun q t => decide (p q≠.halt → p t≠.halt))
def order (p : Table m) (r : Rank m) := test p (fun q t => decide (r t≤r q))

theorem sink_iff : sink p=true ↔ closed p := by
  simp only [sink,tests,decide_eq_true_eq,closed,stopped]

theorem order_iff : order p r=true ↔ ordered p r := by
  simp only [order,tests,decide_eq_true_eq,ordered]

local instance (p : Table m) : Decidable (Blind.blind p) := by
  unfold Blind.blind
  infer_instance

local instance (p : Table m) : Decidable (Blind.terminal p) := by
  unfold Blind.terminal
  infer_instance

local instance (p : Table m) : Decidable (Transfer.single p) := by
  unfold Transfer.single
  infer_instance

def smallTable (p : Table m) :=
  decide (((Paths.labels m).filter (fun q => decide (p q≠.halt))).length≤5)

theorem smallTable_few (g : smallTable p=true) : few p := by
  intro l n v
  exact Nat.le_trans (Pool.length_le n (fun i w =>
    List.mem_filter.mpr ⟨Pool.label_mem _,decide_eq_true (v i w)⟩))
    (of_decide_eq_true g)

def localTest (p : Table m) :=
  sink p || decide (Blind.terminal p) || decide (Blind.terminal (swapped p)) ||
    decide (Blind.blind p) || decide (Blind.blind (swapped p)) ||
    (decide (Transfer.single p) && decide (Transfer.single (swapped p)))

theorem localTest_iff : localTest p=true ↔ simple p := by
  simp only [localTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,sink_iff,simple,Transfer.pair]
  simp only [or_assoc,or_left_comm,or_comm]

def ok (p : Table m) := smallTable p || localTest p

theorem ok_iff : ok p=true ↔ simple p := by
  rw [ok,Bool.or_eq_true,localTest_iff]
  exact ⟨fun g => g.elim (fun v => five (smallTable_few v)) id,Or.inr⟩

def check (p : Table m) (r : Rank m) :=
  order p r && (Paths.labels m).all (fun q => ok (restrict p r (r q)))

theorem verified : check p r=true ↔ Plan p r := by
  simp only [check,Bool.and_eq_true,order_iff,List.all_eq_true,ok_iff]
  exact ⟨fun ⟨a,v⟩ => ⟨a,fun q => v _ (Pool.label_mem q)⟩,
    fun e => ⟨e.order,fun i _ => e.region i⟩⟩

theorem accepted (c : check p r=true) (v : covers s b) (free : Sheet.Mask m) :
    (Sheet.simulation p).Rel s (row p r free s b) :=
  start free (verified.mp c) v

end Rule30.Two.Column.Path.Region
