import Rule30.WatchSet

/-!
A read of both banks. If the stored payload is one, the station
reports at tick 26. Otherwise the mode bit becomes the next live
accumulator and the rest of the program resumes.
-/
namespace Rule30.Watched.Control.Store.Banks

def sense : List Nat := [5,3,1,3,5,3]
def passOn : List Nat := sense++[3,3]

theorem sense_time : (plan sense).length=26 := by decide +kernel
theorem pass_time : (plan passOn).length=34 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem positive : ∀ m : Bool,
    check (width m) (fun i => i.testBit 0) (plan sense) (seeds m true)=true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem negative : ∀ m : Bool,
    check (width m) (fun i => Replay.fits i m) (plan passOn) (seeds m false)=true := by
  decide +kernel

def extract (x : Nat) := Replay.out passOn x

variable {x : Nat} {m : Bool}

theorem detected (h : Tagged x m true) (cs : List Nat) :
    First (launch (passOn++cs) x) 26 := by
  obtain ⟨i,j⟩ := h.checked sense ([3,3]++cs) (positive m)
  rw [sense_time] at i
  rw [passOn,List.append_assoc]
  apply i.report
  rw [gate]
  have p := lower m
  exact (initial _ (width m) 0 (by omega)).trans j

theorem forwarded (h : Tagged x m false) (cs : List Nat) :
    Held (extract x) m ∧ Gap (launch (passOn++cs) x) 34 (input cs (extract x)) := by
  obtain ⟨i,j⟩ := h.checked passOn cs (negative m)
  rw [pass_time] at i
  have p := lower m
  have t : Match (feed (plan passOn) x) (feed (plan passOn) x%2^(width m)) 13 :=
    fun k hk => initial _ _ _ (by omega)
  obtain ⟨u,v⟩ := Replay.sound t j
  refine ⟨v,?_⟩
  rw [input,extract,Replay.out,low u]
  exact i

end Rule30.Watched.Control.Store.Banks
