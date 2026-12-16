import Rule30.PentaTollEastStrikeGridMemory

/-! A fixed detector can recognize any finite word on repeated blocks
of real eastern pickups. Optional positions in the prefix can be left
unconstrained. One register bit records whether the block still fits. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Memory.Pattern
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

abbrev Prefix := List (Option Bool)
def required (w : Prefix) (i : Nat) := w[i]?.getD none
def fits (r : Option Bool) (b : Bool) := r=none ∨ r=some b

def check : Option Bool → Command
  | none => (4,10)
  | some false => (4,2)
  | some true => (4,8)

def report (b : Bool) : Command := (if b then 3 else 1,15)

def program (w : Prefix) (b : Bool) : Program := fun k =>
  let i := k%(w.length+1)
  if i=w.length then report b else check (required w i)

theorem repeats (w : Prefix) (b : Bool) : Controller.Repeats (program w b) 0 (w.length+1) := by
  refine ⟨by omega,fun i _ => ?_⟩
  simp only [program,Nat.add_mod_right]

theorem inspect (r : Option Bool) (q b : Bool) :
    (write (check r) q b=true ↔ q=true ∧ fits r b) ∧ test (check r) q b=false := by
  unfold fits
  cases r with
  | none => cases q <;> cases b <;> decide +kernel
  | some r => cases r <;> cases q <;> cases b <;> decide +kernel

theorem final (v q b : Bool) :
    write (report v) q b=true ∧ (test (report v) q b=true ↔ q=true ∧ b=v) :=
  by decide +revert +kernel

def start (w : Prefix) (j : Nat) := (w.length+1)*j

variable {w : Prefix} {b : Bool} {x : Row} {j i : Nat}

theorem offset (w : Prefix) (j : Nat) (h : i≤w.length) :
    (start w j+i)%(w.length+1)=i := by
  have e : i%(w.length+1)=i := Nat.mod_eq_of_lt (by omega)
  rw [start,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,e,e]

theorem last (w : Prefix) (b : Bool) (j : Nat) :
    program w b (start w j+w.length)=report b := by
  rw [program,offset w j (Nat.le_refl _),if_pos rfl]

theorem ready (w : Prefix) (b : Bool) (x : Row) (j : Nat) :
    register (program w b) x true (start w j)=true := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [show start w (j+1)=start w j+w.length+1 by unfold start;rw [Nat.mul_succ];omega,
      register,last]
    exact (final _ _ _).1

theorem checked (x : Row) (j : Nat) (b : Bool) (l : i≤w.length) :
    register (program w b) x true (start w j+i)=true ↔
      ∀u,u<i → fits (required w u) (pickup x (start w j+u)) := by
  induction i with
  | zero => simp [ready]
  | succ i ih =>
    have a : program w b (start w j+i)=check (required w i) := by
      simp only [program,offset w j (show i≤w.length by omega),if_neg (by omega : i≠w.length)]
    rw [←Nat.add_assoc,register,a,(inspect _ _ _).1,ih (by omega)]
    constructor
    · rintro ⟨h,v⟩ u l
      by_cases e : u=i
      · subst u;exact v
      exact h _ (by omega)
    exact fun h => ⟨fun u m => h u (by omega),h i (by omega)⟩

def occurs (w : Prefix) (b : Bool) (x : Row) (j : Nat) :=
  (∀i,i<w.length → fits (required w i) (pickup x (start w j+i))) ∧
  pickup x (start w j+w.length)=b

theorem ending (w : Prefix) (b : Bool) (x : Row) (j : Nat) :
    event (program w b) x true (start w j+w.length)=true ↔ occurs w b x j := by
  rw [event,last,(final _ _ _).2,checked x j b (Nat.le_refl _)]
  rfl

theorem history (w : Prefix) (b : Bool) (x : Row) (k : Nat) :
    event (program w b) x true k=true ↔
    ∃j,k=start w j+w.length ∧ occurs w b x j := by
  constructor
  · intro h
    by_cases d : k%(w.length+1)=w.length
    · let j := k/(w.length+1)
      have e : k=start w j+w.length := by
        have a := Nat.mod_add_div k (w.length+1)
        unfold start j
        omega
      rw [e] at h
      exact ⟨j,e,(ending w b x j).mp h⟩
    have f : program w b k=check (required w (k%(w.length+1))) := by simp [program,d]
    rw [event,f,(inspect _ _ _).2] at h
    contradiction
  rintro ⟨j,rfl,h⟩
  exact (ending w b x j).mpr h

def receiver (w : Prefix) (b : Bool) := install (program w b) true 0 (w.length+1)

theorem detect (w : Prefix) (b : Bool) (u : List Bool) (t : Nat) :
    let x := (receiver w b).row u
    single x t ↔ ∃j,t=524288*(start w j+w.length)+70515 ∧ occurs w b x j := by
  have h := (unedited (repeats w b) true u).2
  dsimp only [receiver]
  rw [h.1,h.2]
  constructor
  · rintro ⟨k,rfl,v⟩
    obtain ⟨j,rfl,a⟩ := (history w b _ k).mp v
    exact ⟨j,rfl,a⟩
  rintro ⟨j,rfl,v⟩
  exact ⟨start w j+w.length,rfl,(ending w b _ j).mpr v⟩

end Rule30.Penta.Toll.East.StrikeGrid.Memory.Pattern
