import Rule30.PentaTollEastStrikeGridMemory

/-! Sample, wait an arbitrary number of complete slots, compare and
repeat. The test is on the two actual pickups of this one unedited
orbit. No equality of the intervening pickups is required. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Memory.Delay
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def select (a b : Bool) : Choice := ⟨(label a b).val,by omega⟩

/-- 12 stores the fresh cell, 10 retains the old cell, 6 writes XOR. -/
def program (d : Nat) (a b : Bool) : Program := fun k =>
  if k%(d+2)=0 then (4,12) else if k%(d+2)=d+1 then (select a b,6) else (4,10)

theorem repeats (d : Nat) (a b : Bool) : Controller.Repeats (program d a b) 0 (d+2) := by
  refine ⟨by omega,fun i _ => ?_⟩
  simp only [program,Nat.add_mod_right]

theorem operations (q b : Bool) :
    write (4,12) q b=b ∧ write (4,10) q b=q ∧ test (4,12) q b=false ∧
    test (4,10) q b=false := by decide +revert +kernel

theorem compare (q r a b : Bool) :
    (test (select a b,6) q r=true ↔ q=a ∧ r=b) ∧
    write (select a b,6) q r=(q ^^ r) := by decide +revert +kernel

variable {j d n : Nat} {a b : Bool}

theorem offset (h : j%(d+2)=0) (l : n<d+2) : (j+n)%(d+2)=n := by
  rw [Nat.add_mod,h,Nat.zero_add,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt l]

theorem retained (h : j%(d+2)=0) (l : n≤d) (x : Row) (q a b : Bool) :
    register (program d a b) x q (j+n+1)=pickup x j := by
  induction n with
  | zero =>
    rw [Nat.add_zero,register,show program d a b j=(4,12) by simp [program,h]]
    exact (operations _ _).1
  | succ n ih =>
    have p : program d a b (j+(n+1))=(4,10) := by
      rw [program,offset h (by omega : n+1<d+2),if_neg (by omega),if_neg (by omega)]
    rw [register,p,(operations _ _).2.1,←Nat.add_assoc,ih (by omega)]

theorem admission (x : Row) (q : Bool) (k : Nat) :
    event (program d a b) x q k=true ↔ k%(d+2)=d+1 ∧
    register (program d a b) x q k=a ∧ pickup x k=b := by
  let r := register (program d a b) x q k
  change test (program d a b k) r (pickup x k)=true ↔ _
  by_cases h : k%(d+2)=d+1
  · rw [show program d a b k=(select a b,6) by simp [program,h],(compare _ _ _ _).1]
    exact ⟨fun e => ⟨h,e⟩,fun e => e.2⟩
  have u : test (program d a b k) r (pickup x k)=false := by
    rw [program,if_neg h]
    split
    · exact (operations _ _).2.2.1
    exact (operations _ _).2.2.2
  simp [u,h]

theorem history (x : Row) (q : Bool) (k : Nat) :
    event (program d a b) x q k=true ↔
    ∃j, j%(d+2)=0 ∧ k=j+d+1 ∧ pickup x j=a ∧ pickup x k=b := by
  rw [admission]
  constructor
  · rintro ⟨l,h,g⟩
    let j := (d+2)*(k/(d+2))
    have w : j%(d+2)=0 := Nat.mul_mod_right _ _
    have e : k=j+d+1 := by
      have z := Nat.mod_add_div k (d+2)
      unfold j
      omega
    rw [e,retained w (Nat.le_refl d)] at h
    exact ⟨j,w,e,h,g⟩
  rintro ⟨j,w,rfl,h,g⟩
  rw [retained w (Nat.le_refl d)]
  exact ⟨by rw [Nat.add_assoc,offset w (by omega : d+1<d+2)],h,g⟩

def receiver (d : Nat) (a b : Bool) := install (program d a b) false 0 (d+2)

theorem coincidence (d : Nat) (a b : Bool) (u : List Bool) (t : Nat) :
    let x := (receiver d a b).row u
    single x t ↔ ∃j, j%(d+2)=0 ∧ t=524288*(j+d+1)+70515 ∧
      run x (524288*j+69193) 220=a ∧ run x (524288*(j+d+1)+69193) 220=b := by
  have h := (unedited (repeats d a b) false u).2
  dsimp only [receiver]
  rw [h.1,h.2]
  constructor
  · rintro ⟨k,rfl,p⟩
    obtain ⟨j,w,rfl,v⟩ := (history _ _ _).mp p
    exact ⟨j,w,rfl,v⟩
  rintro ⟨j,w,rfl,v⟩
  exact ⟨j+d+1,rfl,(history _ _ _).mpr ⟨j,w,rfl,v⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Memory.Delay
