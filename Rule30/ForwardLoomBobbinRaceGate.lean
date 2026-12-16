import Rule30.ForwardLoomBobbinRace

/-! One comparator. Both sides are installed without inspecting the
other depth. Earlier arrival writes a stable positive signal. Later
arrival loses its payload and still finishes its outstanding timers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race

def low : Tape := [0,0,0,0,0]
def odd : Tape := [2,2,2,2,2]
def even : Tape := [1,1,1,1,1]
def spent : Tape := [3,3,3,3,3]

def flag (b : Bool) : Tape := if b then low else []

def race (i j : Nat) := wait (2*j+1) (guard 3 (2*i) even)

theorem hold (n : Nat) : Runs n low low := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.chain (Runs.step rfl)

theorem swing (i : Nat) : Runs (2*i) even even := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ]
    exact ih.chain ((Runs.step (show send 0 even=⟨0,odd⟩ from rfl)).chain (Runs.step rfl))

theorem early (i j : Nat) (h : i≤j) :
    Runs (2*j+4) (race i j) low := by
  have a : Runs (2*i+1) (guard 3 (2*i) even) low :=
    release (swing i) (show send 3 even=⟨3,low⟩ from rfl)
  have b := a.chain (hold (2*j-2*i))
  rw [show 2*i+1+(2*j-2*i)=2*j+1 by omega] at b
  exact wait_runs b (show send 2 low=⟨2,odd⟩ from rfl)
    (show send 0 odd=⟨0,even⟩ from rfl) rfl

theorem interrupt (k : Nat) :
    ∃v w,send 2 (guard 3 (k+1) odd)=⟨2,v⟩ ∧ send 0 v=⟨0,w⟩ ∧
      send 3 w=⟨3,guard 3 k []⟩ := by
  obtain ⟨a,b,c⟩ := suspend (plain k 3)
  obtain ⟨d,e,f⟩ := suspend (plain k 2)
  have x := joined a (joined (show send 2 odd=⟨2,spent⟩ from rfl) d)
  have y := joined b (joined (show send 0 spent=⟨0,[]⟩ from rfl) e)
  have z := joined c (joined (show send 3 []=⟨3,[]⟩ from rfl) f)
  refine ⟨_,_,?_,y,z⟩
  rw [guard,Nat.add_comm k 1,split 1 k,split 1 k]
  exact x

theorem paused (i j : Nat) (h : j<i) :
    Runs (2*j+4) (race i j) (guard 3 (2*i-(2*j+2)) []) := by
  let k := 2*i-(2*j+2)
  have a : Runs (2*j+1) even odd := (swing j).chain (Runs.step rfl)
  have b := guard_runs 3 (k+1) a
  rw [show 2*j+1+(k+1)=2*i by unfold k;omega] at b
  obtain ⟨v,w,c,d,e⟩ := interrupt k
  exact wait_runs b c d e

theorem late (i j : Nat) (h : j<i) :
    Runs (2*i+3) (race i j) [] := by
  have a : Runs (2*i-(2*j+2)+1) (guard 3 (2*i-(2*j+2)) []) [] :=
    release (Runs.neutral _) (send.nil _)
  have b := (paused i j h).chain a
  rwa [show 2*j+4+(2*i-(2*j+2)+1)=2*i+3 by omega] at b

/-- The bound only aligns parallel comparators. It does not enter
the encoding of either operand. -/
theorem compare (i j n : Nat) (a : 2*i+3≤n) (b : 2*j+4≤n) :
    Runs n (race i j) (flag (decide (i≤j))) := by
  by_cases h : i≤j
  · rw [flag,if_pos (by simpa using h)]
    have g := (early i j h).chain (hold (n-(2*j+4)))
    rwa [Nat.add_sub_of_le b] at g
  rw [flag,if_neg (by simpa using h)]
  have g := (late i j (by omega)).chain (Runs.neutral (n-(2*i+3)))
  rwa [Nat.add_sub_of_le a] at g

theorem arbitrary (i j n : Nat) (a : i≤n) (b : j≤n) :
    Runs (2*n+4) (race i j) (flag (decide (i≤j))) :=
  compare _ _ _ (by omega) (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
