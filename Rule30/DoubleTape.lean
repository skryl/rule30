import Rule30.DoubleTapeParity

/-!
Two unbounded spatial magnitudes. In the three-edit board a unit moves
from the second to the first every 2020 ticks until the second is zero.
The alternative launch first makes the opposite transfer. Both produce
a live zero-dependent Rule 30 write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape

/-- All checkpoints on one orbit, including the first zero. The last
four values are an actual neighborhood and its one-step image. -/
theorem machine (w a b : Nat) (le : a≤w) (i : Nat) (hi : i≤b) :
    let x := board w a b
    let t := 2020*i
    let p := dock w+2020*i
    Registers (run x t) p (a+i) (b-i) ∧
    run x t 200=decide (a+i≠0) ∧
    run x t (p+1684)=decide (i<b) ∧
    run x (t+1870) (p+1869)=true ∧ run x (t+1870) (p+1870)=false ∧
    run x (t+1870) (p+1871)=decide (i<b) ∧
    run x (t+1871) (p+1870)=decide (i=b) := by
  have h := (installed w a b le).transfer i hi
  have t : decide (b-i≠0)=decide (i<b) := decide_eq_decide.mpr (by omega)
  have z : decide (b-i=0)=decide (i=b) := decide_eq_decide.mpr (by omega)
  obtain ⟨r,s,u,v⟩ := h.right.write
  dsimp only
  rw [run_add, run_add _ (2020*i) 1871]
  exact ⟨h,h.left.test,h.right.gap.test.trans t,r,s,u.trans t,v.trans z⟩

/-- One unmodified trajectory first drains the left count into the
right (outward) and then drains right back into left. The two zero
flags here have opposite polarities. -/
theorem return_pair (a b k : Nat) (le : k≤a+b) :
    let y := run (launch a b) (date a k)
    Record k (fun j => y (hub a+j)) ∧
    Incoming y (origin a k) (a+b-k) ∧
    y (hub a+3)=decide (k=0) ∧ y (reader a k)=decide (k<a+b) ∧
    run (launch a b) (date a k+1871) (gateSite a k)=decide (k=a+b) := by
  obtain ⟨r,_,_,_,v⟩ := write a b k le
  refine ⟨growing _ _ _,incoming _ _ _ le,(growing a b k).zero,r,?_⟩
  rw [v,r]
  by_cases z : k=a+b
  · simp [z]
  simp [z,show k<a+b by omega]

/-- One physical clearing at a return checkpoint can shorten the
incoming counter, changing the subsequent detector time on that run. -/
theorem shorter (a b k d : Nat) (lt : d<a+b-k) :
    run (launch a b) (date a k) (cell a k d)=true ∧
    ∀ i≤d, run (changed a b k d) (2020*i+1871)
      (gateSite a (k+i))=decide (i=d) := by
  obtain ⟨u,v⟩ := (incoming a b k (by omega)).shorten lt
  rw [show origin a k+1684+1818*d=cell a k d by unfold cell origin reader;omega] at u v
  refine ⟨u,?_⟩
  intro i hi
  rw [changed,run_add,
    show gateSite a (k+i)=origin a k+2020*i+1870 by unfold gateSite origin;omega]
  exact (v.step i hi).write.2.2.2.trans (decide_eq_decide.mpr (by omega))


/-- Two additional data cells, with no dependence on the incoming count. -/
def loaded (w a b : Nat) (p r : Bool) : Row := fun j =>
  if j=dock w-3 then p else if j=dock w-2 then !r else board w a b j

theorem load (w a b : Nat) (le : a≤w) (p r : Bool) :
    let x := loaded w a b p r
    Registers x (dock w) a b ∧ x (dock w-3)=p ∧ x (dock w-2)=(!r) := by
  have h := installed w a b le
  refine ⟨⟨h.left.copy ?_,h.right.copy ?_,h.apart⟩,?_,?_⟩
  · intro j hj
    unfold leftCell at hj
    unfold loaded dock
    rw [if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [loaded,if_neg (by omega),if_neg (by omega)]
  · rw [loaded,if_pos rfl]
  rw [loaded,if_neg (by omega),if_pos rfl]

/-- The same program and two operand bits run through arbitrarily
many positive rounds. On the first zero the physical Toffoli output
changes from P XOR R to P. All sites use the original time-zero row. -/
theorem toffoli (w a b : Nat) (le : a≤w) (p r : Bool) (i : Nat) (hi : i≤b) :
    let x := loaded w a b p r
    let t := 2020*i
    let j := dock w+2020*i
    Registers (run x t) j (a+i) (b-i) ∧
    run x t (j-3)=p ∧ run x t (j-2)=(!r) ∧
    run x (t+1871) (j+1870)=decide (i=b) ∧
    run x (t+1872) (j+1869)=(p ^^ (r && decide (i<b))) ∧
    run x (t+1872) (j+1870)=r := by
  obtain ⟨h,u,v⟩ := load w a b le p r
  obtain ⟨m,n⟩ := h.right.carry i hi
  have s := h.transfer i hi
  have z := s.right.write.2.2.2
  have f := s.right.toffoli
  dsimp only
  rw [run_add _ _ 1871,run_add _ _ 1872]
  rw [m,n,u,v,Bool.not_not,
    show decide (b-i≠0)=decide (i<b) by exact decide_eq_decide.mpr (by omega)] at f
  exact ⟨s,m.trans u,n.trans v,z.trans (decide_eq_decide.mpr (by omega)),f⟩


/-- P and S are independent of both magnitudes. Two extra cells
connect the gate output to a persistent parity accumulator. -/
def accumulator (w a b : Nat) (p s : Bool) : Row := fun j =>
  if j=dock w-5 then s else if j=dock w-4 then !p else loaded w a b p true j

theorem start (w a b : Nat) (le : a≤w) (p s : Bool) :
    let x := accumulator w a b p s
    Registers x (dock w) a b ∧ Store x (dock w) p s := by
  obtain ⟨h,u,v⟩ := load w a b le p true
  refine ⟨⟨h.left.copy ?_,h.right.copy ?_,h.apart⟩,?_,?_,?_,?_⟩
  · intro j hj
    unfold leftCell at hj
    unfold accumulator dock
    rw [if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [accumulator,if_neg (by omega),if_neg (by omega)]
  · rw [accumulator,if_pos rfl]
  · rw [accumulator,if_neg (by omega),if_pos rfl]
  · rw [accumulator,if_neg (by omega),if_neg (by omega)]
    exact u
  rw [accumulator,if_neg (by omega),if_neg (by omega)]
  exact v

/-- Each transfer changes the saved parity. The first gate writes
the zero flag. The next two gates use it and the current memory. -/
theorem parity (w a b : Nat) (le : a≤w) (p s : Bool) (i : Nat) (hi : i≤b) :
    let x := accumulator w a b p s
    let t := 2020*i
    let j := dock w+2020*i
    let q := s ^^ decide (i%2=1)
    Registers (run x t) j (a+i) (b-i) ∧ Store (run x t) j p q ∧
    run x (t+1871) (j+1870)=decide (i=b) ∧
    run x (t+1872) (j+1867)=(!q) ∧ run x (t+1872) (j+1868)=false ∧
    run x (t+1872) (j+1869)=(p ^^ decide (i<b)) ∧
    run x (t+1873) (j+1868)=(q ^^ p ^^ decide (i=b)) := by
  obtain ⟨h,u⟩ := start w a b le p s
  have r := h.transfer i hi
  have v := u.accumulate h.right i hi
  have f := v.read r.right
  have z := r.right.write.2.2.2
  have e : decide (b-i=0)=decide (i=b) := decide_eq_decide.mpr (by omega)
  have d : decide (b-i≠0)=decide (i<b) := decide_eq_decide.mpr (by omega)
  rw [e,d] at f
  dsimp only
  rw [run_add _ _ 1871,run_add _ _ 1872,run_add _ _ 1873]
  exact ⟨r,v,z.trans e,f⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
