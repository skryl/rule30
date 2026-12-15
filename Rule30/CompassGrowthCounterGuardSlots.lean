import Rule30.CompassGrowthCounterGuardEdit

/-!
One physical origin for a whole program prefix. A universal calibration
makes site zero dark at every candidate arrival. Changing a completed
DECJZ lights its own slot and preserves every earlier raw observation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard

variable {k : Nat} (p : Program k) (c : State k) (n : Nat)

def distance := 2^(height p c n)-start p c+phase (slot p c n+1)
def time (j : Nat) := distance p c n+depth j
def series := seed p c (distance p c n)
def changed (i : Nat) := altered p c (distance p c n) i

theorem dark_at {j : Nat} (l : j≤slot p c n) : run (series p c n) (time p c n j) 0=false := by
  have h : j<height p c n := by unfold height;omega
  have b := room p c (Nat.le_refl n)
  have y : start p c+time p c n j=2^(height p c n)+phase (slot p c n+1)+depth j := by
    unfold time distance
    omega
  rw [series,moving,show (0:Int)+↑(distance p c n)-↑(time p c n j)= -↑(depth j) by
    unfold time;omega,y]
  change cell (2^(height p c n)+phase (slot p c n+1)) j=_
  rw [same _ h]
  exact dark (by omega)

theorem ordered {i j : Nat} (l : i<j) :
    time p c n (address p c i)<time p c n (address p c j) := by
  have h : address p c i<address p c j :=
    by
      induction j with
      | zero => omega
      | succ j ih =>
        have g := (growth p c j).1
        by_cases e : i=j
        · rw [e];exact g
        exact Nat.lt_trans (ih (by omega)) g
  exact Nat.add_lt_add_left (order h) _

theorem slots {i : Nat} (l : i≤n) (h : branch (p (source p c i).pc)=true) :
    let t := time p c n (address p c i)
    let y := changed p c n i
    stamp p c i<t ∧ (∀ r<t, ∀ j≥0, y r j=run (series p c n) r j) ∧
      run (series p c n) t 0=false ∧ y t 0=true ∧
      (∀ j>0, y t j=run (series p c n) t j) := by
  have b := room p c l
  have u : stamp p c i<time p c n (address p c i) := by
    unfold time distance
    omega
  have e : address p c i≤slot p c n := by
    have z := (range p c i).2
    unfold slot at *
    omega
  have q := dark_at p c n e
  obtain ⟨a,r,d⟩ := response p c (distance p c n) i h (Nat.le_of_lt u)
  refine ⟨u,a,q,?_,d⟩
  apply Bool.not_eq_false _ |>.mp
  exact fun f => r (f.trans q.symm)

theorem prescribed (e : k%2=0) {i : Nat} (l : i≤n) (h : branch (p (source p c i).pc)=true) :
    let t := time p c n (slot p c i)
    let y := changed p c n i
    (∀ r<t, ∀ j≥0, y r j=run (series p c n) r j) ∧
      run (series p c n) t 0=false ∧ y t 0=true := by
  have f := slots p c n l h
  rw [location p c e i] at f
  exact ⟨f.2.1,f.2.2.1,f.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
