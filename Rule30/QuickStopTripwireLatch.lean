import Rule30.QuickStopTripwireRound

/-! The first singleton that does not rewrite 11 determines the
then-current packet length and the first empty tape. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def row (x : Row) (k : Nat) := run x (11*k)
def choice (x : Row) (j : Nat) := select (pins (row x (2*j)))
def stop (x : Row) (j : Nat) := decide (choice x j≠.eleven)
def countdown (s : Slot) := if s=.zero then 2 else 3
def empty (x : Row) (j : Nat) := 2*j+countdown (choice x j)
def loss (x : Row) (j : Nat) := 11*empty x j+21

variable {x : Row} {s : Slot} {k j : Nat}

theorem row_next (x : Row) (k : Nat) : row x (k+1)=run (row x k) 11 := by
  rw [row,row,Nat.mul_succ,run_add]

theorem write (h : Displays (row x k) .one) :
    Displays (row x (k+1)) (select (pins (row x k))) := by
  rw [row_next]
  apply h.next
  rw [advance,select]
  split
  · decide
  split <;> decide

theorem pass (h : Displays (row x (2*j)) .one) (g : stop x j=false) :
    Displays (row x (2*j+1)) .eleven ∧ Displays (row x (2*(j+1))) .one := by
  have h' : Displays (row x (2*j+1)) (choice x j) := write h
  simp only [stop,decide_eq_false_iff_not,Decidable.not_not] at g
  rw [g] at h'
  rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega,row_next x (2*j+1)]
  exact ⟨h',h'.next (by simp [advance])⟩

def Holds (x : Row) (j : Nat) :=
  Displays (row x (2*j)) .one ∧
  ∀i<j,Displays (row x (2*i)) .one ∧ Displays (row x (2*i+1)) .eleven

theorem Board.waiting (a : Board x) (h : ∀i<j,stop x i=false) : Holds x j := by
  induction j with
  | zero => exact ⟨a.starts.1,fun i l => by omega⟩
  | succ j ih =>
    have g := ih (fun i l => h i (by omega))
    have p := pass g.1 (h _ (by omega))
    refine ⟨p.2,fun i l => ?_⟩
    rcases (show i<j ∨ i=j by omega) with v|rfl
    · exact g.2 _ v
    exact ⟨g.1,p.1⟩

theorem Board.before (a : Board x) (h : ∀i<j,stop x i=false) :
    ∀i≤2*j,trial x i=false := by
  intro i l
  have w := a.waiting h
  rcases (show i=2*j ∨ i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with v|v|v
  · rw [v];exact w.1.1.wait
  · by_cases e : i=2*j
    · rw [e];exact w.1.1.wait
    rw [v];exact (w.2 (i/2) (by omega)).1.1.wait
  rw [v];exact (w.2 (i/2) (by omega)).2.1.wait

theorem ends (h : Displays (row x k) .vacant) : trial x (k+1)=true := by
  change hit (row x (k+1))=true
  rw [row_next]
  exact h.1.signal (by rw [target,h.2];rfl)

theorem short (a : Board x) (h : ∀i<j,stop x i=false) (e : choice x j=.zero) :
    Displays (row x (2*j+1)) .zero ∧ Displays (row x (2*j+2)) .vacant ∧
    First (trial x) (2*j+3) := by
  have q : Displays (row x (2*j+1)) (choice x j) := write (a.waiting h).1
  rw [e] at q
  have d : Displays (row x (2*j+2)) .vacant := by
    rw [show 2*j+2=2*j+1+1 by omega,row_next x (2*j+1)]
    exact q.next (by simp [advance])
  refine ⟨q,d,ends d,fun i l => ?_⟩
  rcases (show i≤2*j ∨ i=2*j+1 ∨ i=2*j+2 by omega) with v|rfl|rfl
  · exact a.before h i v
  · exact q.1.wait
  exact d.1.wait

theorem long (a : Board x) (h : ∀i<j,stop x i=false) (e : choice x j=.ten) :
    Displays (row x (2*j+1)) .ten ∧ Displays (row x (2*j+2)) .zero ∧
    Displays (row x (2*j+3)) .vacant ∧ First (trial x) (2*j+4) := by
  have q : Displays (row x (2*j+1)) (choice x j) := write (a.waiting h).1
  rw [e] at q
  have d : Displays (row x (2*j+2)) .zero := by
    rw [show 2*j+2=2*j+1+1 by omega,row_next x (2*j+1)]
    exact q.next (by simp [advance])
  have f : Displays (row x (2*j+3)) .vacant := by
    rw [show 2*j+3=2*j+2+1 by omega,row_next x (2*j+2)]
    exact d.next (by simp [advance])
  refine ⟨q,d,f,ends f,fun i l => ?_⟩
  rcases (show i≤2*j ∨ i=2*j+1 ∨ i=2*j+2 ∨ i=2*j+3 by omega) with v|rfl|rfl|rfl
  · exact a.before h i v
  · exact q.1.wait
  · exact d.1.wait
  exact f.1.wait

end Rule30.Quick.Stop.Free.Tripwire
