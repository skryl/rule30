import Rule30.TwoBanks

namespace Rule30.TwoBanks
open Pulse Writeback

def xSite (j : Bool) : Int := if j then 4 else 3
def ySite (j : Bool) : Int := if j then 2 else 1
def change (x : Row) (i : Int) := put x i (!x i)
def changeX (s : State) (j : Bool) := {s with X := toggle s.X j}
def changeY (s : State) (j : Bool) := {s with Y := toggle s.Y j}

variable {s : State} {x : Row}

theorem Loaded.inputs (h : Loaded x s) (j : Bool) :
    x (xSite j) = get s.X j ∧ x (ySite j) = get s.Y j := by
  cases j
  · exact ⟨h 3,h 1⟩
  · exact ⟨h 4,h 2⟩

theorem editX (h : Loaded x s) (j : Bool) :
    Loaded (change x (xSite j)) (changeX s j) := by
  intro i
  rw [change,put,h i,(h.inputs j).1]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    cases j <;> simp [xSite,layout,changeX,toggle,get]
  | i+6 => rw [if_neg (by cases j <;> simp [xSite] <;> omega)]; rfl

theorem editY (h : Loaded x s) (j : Bool) :
    Loaded (change x (ySite j)) (changeY s j) := by
  intro i
  rw [change,put,h i,(h.inputs j).2]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    cases j <;> simp [ySite,layout,changeY,toggle,get]
  | i+6 => rw [if_neg (by cases j <;> simp [ySite] <;> omega)]; rfl

theorem next (s : State) :
    (cycle s).addr = get (cycle s).X s.clock ∧
    (cycle s).prev = s.addr := by
  simp [State.addr,State.prev,cycle,toggled]

theorem write (h : Loaded x s) (j : Bool) :
    cell x 4096 (xSite j) = (x (xSite j) ^^ decide (j=s.clock)) ∧
    cell x 4096 (ySite j) = (x (ySite j) ^^ decide (j=s.addr)) := by
  obtain ⟨a,b⟩ := h.step.1.inputs j
  rw [a,b,(h.inputs j).1,(h.inputs j).2]
  simp only [cycle,toggled,show (s.clock = j) ↔ (j = s.clock) from eq_comm,
    show (s.addr = j) ↔ (j = s.addr) from eq_comm,and_self]

/-- The X bit written at the first return controls exactly one of two
Y writes at the next return. The later read goes into R at address 0. -/
theorem route (h : Loaded x s) (n : Nat) (j : Bool) :
    let u := cell x (4096*n)
    let v := cell u 4096
    let w := cell v 4096
    let a := (execute s n).clock
    let b := v (xSite a)
    v (xSite a) = !u (xSite a) ∧
    w (ySite j) = (v (ySite j) ^^ decide (j=b)) ∧
    cell w (lag (cycle (cycle (execute s n))).direct) 0 = (polarity (cycle (cycle (execute s n))) ^^ w (ySite b)) := by
  dsimp only
  have m := h.forever n
  have k := m.step.1
  have q : cell (cell x (4096*n)) 4096 (xSite (execute s n).clock) =
      (cycle (execute s n)).addr := (k.inputs _).1.trans (next _).1.symm
  refine ⟨by simp [(write m _).1],?_,?_⟩
  · rw [q,(write k _).2]
  · rw [q,k.step.1.step.2,probe,(next _).2,(k.step.1.inputs _).2]

/-- Undoing precisely the new X write switches both Y outputs.
Changing the other X cell leaves both Y outputs unchanged. -/
theorem selectX (h : Loaded x s) (i j : Bool) :
    let v := cell x 4096
    cell (change v (xSite i)) 4096 (ySite j) =
      (cell v 4096 (ySite j) ^^ decide (i=s.clock)) := by
  dsimp only
  have k := h.step.1
  have a := editX k i
  rw [(write a _).2,(write k _).2,(a.inputs j).2,(k.inputs j).2]
  have eq : (changeX (cycle s) i).addr =
      ((cycle s).addr ^^ decide (i=s.clock)) := by
    simp [State.addr,changeX,toggled,cycle]
  rw [eq]
  change (get (cycle s).Y j ^^ _) = _
  cases (cycle s).addr <;> cases j <;> cases decide (i=s.clock) <;> simp

/-- The output R is sensitive to exactly the Y cell that was written. -/
theorem selectY (h : Loaded x s) (i : Bool) :
    let y := cell x 4096
    cell (change y (ySite i)) (lag (cycle s).direct) 0 =
      (cell y (lag (cycle s).direct) 0 ^^ decide (i=s.addr)) := by
  dsimp only
  have k := h.step.1
  have u := (editY k i).step.2
  change cell _ (lag (cycle s).direct) 0 = _ at u
  rw [u,k.step.2,probe,probe]
  change (polarity (cycle s) ^^ get (toggle (cycle s).Y i) (cycle s).prev) = _
  rw [toggled,(next _).2]
  simp [Bool.xor_assoc]

theorem returns (s : State) : execute s 8 = s := by
  rcases s with ⟨q,a,⟨b,c⟩,⟨d,e⟩,f⟩
  decide +revert +kernel

theorem Loaded.returns (h : Loaded x s) (n : Nat) :
    Loaded (cell x (32768*n)) s := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.mul_succ,step_rows]
    have r := ih.forever 8
    rw [TwoBanks.returns] at r
    exact r

/-- A single changed X bit continues selecting a different Y destination.
There is no further edit in either orbit. -/
theorem persistent (h : Loaded x s) (i j : Bool) (n : Nat) :
    let y := cell x 4096
    let t := 32768*n+4096
    cell (change y (xSite i)) t (ySite j) =
      (cell y t (ySite j) ^^ decide (i=s.clock)) := by
  dsimp only
  rw [step_rows _ (32768*n),step_rows _ (32768*n)]
  have g (s : State) (y : Row) (h : Loaded y s) :
      cell (cell y (32768*n)) 4096 (ySite j) = cell y 4096 (ySite j) :=
    ((h.returns n).step.1.inputs j).2.trans (h.step.1.inputs j).2.symm
  rw [g _ _ (editX h.step.1 i),g _ _ h.step.1]
  exact selectX h i j

theorem direct (h : Loaded x s) (q : s.direct = true) :
    let y := cell x 4096
    cell y 3404 0 = (y 0 ^^ y (ySite s.addr)) := by
  have k := h.step.1
  have t := k.step.2
  have zero : cell x 4096 0 = (cycle s).R := k 0
  have keep : (cycle s).direct = true := q
  dsimp only
  rw [zero,(k.inputs _).2]
  simpa only [keep,lag,probe,polarity,(next _).2,if_true] using t

end Rule30.TwoBanks
