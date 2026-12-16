import Rule30.PentaPostWire

/-! A sparse schedule can reserve just the matching west cells.
Every other western cell can be supplied independently. -/
namespace Rule30.Penta.Post
namespace Sparse
set_option Elab.async false

def Ordered (clock : Nat → Nat) := ∀ ⦃i j : Nat⦄, i<j → clock i<clock j
def due (clock : Nat → Nat) (d : Nat) :=
  (List.range (d+1)).any fun i => decide (clock i=d)
def mark (clock : Nat → Nat) (r : Signal) (d : Nat) :=
  (List.range (d+1)).any fun i => decide (clock i=d) && r i
def choose (clock : Nat → Nat) (mask : Signal → Signal) (q : Signal) : Signal :=
  fun d => if due clock d then mask q d else polarity q d 0
def wants (clock : Nat → Nat) (r free : Signal) : Signal :=
  fun d => if due clock d then mark clock r d else free d
def column (clock : Nat → Nat) (mask : Signal → Signal) (r free : Signal) :=
  wire (choose clock mask) (wants clock r free)
def setup (clock : Nat → Nat) (mask : Signal → Signal) (r free : Signal) :=
  install (column clock mask r free)

variable {clock : Nat → Nat} {mask : Signal → Signal} (e : Ordered clock)
  (a : Prior mask) (r free : Signal)

theorem later (e : Ordered clock) (n : Nat) : n≤clock n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.lt_of_le_of_lt ih (e (Nat.lt_succ_self _))

theorem timely (e : Ordered clock) (n : Nat) : due clock (clock n)=true := by
  rw [due,List.any_eq_true]
  exact ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le (later e n)),decide_eq_true rfl⟩

theorem wanted (e : Ordered clock) (r : Signal) (n : Nat) : mark clock r (clock n)=r n := by
  rw [Bool.eq_iff_iff,mark,List.any_eq_true]
  constructor
  · rintro ⟨i,_,h⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.lt_trichotomy i n with l|l|l
    · exact False.elim ((Nat.ne_of_lt (e l)) h.1)
    · exact l ▸ h.2
    exact False.elim ((Nat.ne_of_lt (e l)) h.1.symm)
  intro h
  exact ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le (later e n)),by simp [h]⟩

theorem strict (clock : Nat → Nat) (a : Prior mask) : Prior (choose clock mask) := by
  intro q q' d h
  rw [choose,choose,a h,causal h]

include e a in
theorem reports (i : Nat) :
    let q := trace (setup clock mask r free)
    (q (clock i) ^^ mask q (clock i))=r i := by
  have g := prescribed (strict clock a) (wants clock r free) (clock i)
  rw [choose,timely e i,if_pos rfl,wants,timely e i,if_pos rfl,wanted e] at g
  dsimp only [setup];rw [realizes];exact g

include a in
theorem independent (clock : Nat → Nat) (d : Nat) (h : due clock d=false) :
    setup clock mask r free (-↑d)=free d := by
  have g := prescribed (strict clock a) (wants clock r free) d
  rw [choose,h,if_neg (by decide),wants,h,if_neg (by decide)] at g
  rw [setup,west,word,read]
  exact g

include e a in
theorem unique_setup (x : Row) (f : Clear x)
    (h : ∀i,(trace x (clock i) ^^ mask (trace x) (clock i))=r i)
    (w : ∀d,due clock d=false → x (-↑d)=free d) :
    x=setup clock mask r free := by
  apply (dispatch (strict clock a) (wants clock r free) x f).mp
  intro d
  rw [choose,wants]
  by_cases p : due clock d=true
  · rw [if_pos p,if_pos p]
    rw [due,List.any_eq_true] at p
    obtain ⟨i,_,y⟩ := p
    rw [decide_eq_true_eq] at y
    rw [←y,h,wanted e]
  rw [if_neg p,if_neg p,←read,←word,word_at f,w _ (Bool.eq_false_iff.mpr p)]

include e a in
theorem finite_reports (n i : Nat) (l : clock i<n) :
    let q := trace (patch (column clock mask r free) n)
    (q (clock i) ^^ mask q (clock i))=r i := by
  have g := partial_dispatch (strict clock a) (wants clock r free) n (clock i) l
  dsimp only at g
  rw [choose,timely e i,if_pos rfl,wants,timely e i,if_pos rfl,wanted e] at g
  exact g

end Sparse
end Rule30.Penta.Post
