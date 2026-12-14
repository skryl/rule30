import Rule30.RotatingBank

/-!
A recurring read and write on five moving cells. The current address
chooses one of two memory cells at tick 80. In stepping mode the value
just written into the low cell controls the data in the high cell at
the next visit. The same high cell is then read and written in turn.
-/
namespace Rule30.Rotor
open Ruler Plan.Packed

def Window (x : Row) (j : Int) (n : Nat) := Powered x j (3705*n)

def state (x : Row) (j : Int) (n : Nat) := observe (frame x (3705*n)) j

def writes (x : Row) (j : Int) (n : Nat) := observe (frame x (3705*n+80)) j

def set (x : Row) (j : Int) (z : Bank) : Row := fun i =>
  if i=j then z.mode else if i=j-1 then z.address else if i=j-2 then z.low
  else if i=j-3 then z.high else if i=j-4 then z.target else x i

def loop (z : Bank) := set (fun i => if i>0 then ground (i-1) else false) 0 z

theorem set_here (x : Row) (j : Int) (z : Bank) : observe (set x j z) j=z := by
  simp [observe,set,show j-1 ≠ j by omega,show j-2 ≠ j by omega,show j-3 ≠ j by omega,
    show j-4 ≠ j by omega,show j-2 ≠ j-1 by omega,show j-3 ≠ j-1 by omega,
    show j-4 ≠ j-1 by omega,show j-3 ≠ j-2 by omega,show j-4 ≠ j-2 by omega,
    show j-4 ≠ j-3 by omega]

theorem outside (x : Row) (j : Int) (z : Bank) (i : Int) (h : i<j-4 ∨ j<i) :
    set x j z i=x i := by
  unfold set
  repeat' first | rw [if_neg (by omega)] | rfl

theorem loop_tails (z : Bank) (i : Int) : (i< -4 → loop z i=false) ∧
    (0<i → loop z i=ground (i-1)) := by
  constructor <;> intro h <;> rw [loop,outside _ _ _ _ (by omega)]
  · exact if_neg (by omega)
  · exact if_pos h

theorem loop_init (z : Bank) : observe (loop z) 0=z := set_here _ _ _

theorem forever (z : Bank) (n : Nat) : Window (loop z) 0 n := fun i hi _ =>
  (loop_tails z i).2 hi

variable {x y : Row} {j : Int} {n k : Nat}

theorem Window.copy (h : Window x j n) (same : ∀ i>j, y i=x i) : Window y j n := by
  intro i hi up
  exact (same i hi).trans (h i hi up)

theorem Window.shrink (h : Window x j n) (lt : k≤n) : Window x j k :=
  Powered.shrink h (by omega)

theorem Window.step (h : Window x j (n+1)) : Window (frame x 3705) j n := by
  unfold Window at *
  rw [show 3705*(n+1)=3705+3705*n by omega] at h
  exact h.again

theorem Window.later (h : Window x j (k+n)) : Window (frame x (3705*k)) j n := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add] at h;simpa only [Nat.mul_zero,origin]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega] at h
    rw [show 3705*(k+1)=3705+3705*k by omega,add]
    exact ih h.step

theorem Window.actions (h : Window x j n) (lt : k<n) :
    writes x j k = (state x j k).instruction ∧
    state x j (k+1) = (state x j k).cycle := by
  have a : Window (frame x (3705*k)) j 1 :=
    Window.later (k:=k) (h.shrink (by omega))
  have b : Powered (frame x (3705*k)) j 3705 := a
  rw [writes,state,state,Nat.mul_succ,add,add]
  exact ⟨(b.shrink (by decide)).instruction,b.cycle⟩

theorem Window.address (h : Window x j n) (lt : k≤n) :
    (state x j k).mode=x j ∧
    (state x j k).address=(x (j-1) ^^ (!x j && decide (k%2=1))) := by
  induction k with
  | zero => simp [state,origin,observe]
  | succ k ih =>
    obtain ⟨m,s⟩ := ih (by omega)
    rw [(h.actions (by omega : k<n)).2,Bank.cycle]
    dsimp only
    rw [m,s,show decide ((k+1)%2=1)= !decide (k%2=1) by
      exact Bool.eq_iff_iff.mpr (by simp;omega)]
    cases x j <;> cases x (j-1) <;> cases decide (k%2=1) <;> decide

theorem Window.selected (h : Window x j n) (lt : k<n) :
    let z := state x j k
    let v := writes x j k
    v.target = (z.target ^^ z.selected) ∧
    (z.address=false → v.low=(!z.low) ∧ v.high=z.high) ∧
    (z.address=true → v.low=z.low ∧ v.high=(!z.high)) := by
  dsimp only
  rw [(h.actions lt).1]
  generalize state x j k=z
  rcases z with ⟨a,s,u,v,b⟩
  decide +revert +kernel

/-- The write to the low cell is an operand in the next high cell.
The second instruction uses that high cell for its target and writes
its complement. That complement persists until the third visit. -/
theorem Window.handoff (h : Window x j n) (enough : k+2≤n)
    (mode : x j=false) (low : (state x j k).address=false) :
    let a := state x j k
    let b := writes x j k
    let c := state x j (k+1)
    let d := writes x j (k+1)
    let e := state x j (k+2)
    b.low=(!a.low) ∧ b.high=a.high ∧
    c.address=true ∧ c.high=(b.high ^^ b.low) ∧
    d.target=(c.target ^^ c.high) ∧ d.high=(!c.high) ∧ d.low=c.low ∧
    e.high=d.high ∧ e.address=false := by
  have m := (h.address (by omega : k≤n)).1.trans mode
  obtain ⟨s,t⟩ := h.actions (by omega : k<n)
  obtain ⟨u,v⟩ := h.actions (by omega : k+1<n)
  dsimp only
  rw [v,u,t,s]
  generalize state x j k=z at m low ⊢
  rcases z with ⟨a,b,c,d,e⟩
  dsimp only at m low
  subst a b
  decide +revert +kernel

/-- In hold mode, a low-address read toggles the low bit. The next
instruction reads this very toggle, independently of the other data. -/
theorem Window.reuse (h : Window x j n) (enough : k+2≤n)
    (mode : x j=true) (low : (state x j k).address=false) :
    let b := writes x j k
    let c := state x j (k+1)
    let d := writes x j (k+1)
    c.address=false ∧ c.low=b.low ∧ d.target=(c.target ^^ b.low) ∧ d.low=(!b.low) := by
  have m := (h.address (by omega : k≤n)).1.trans mode
  obtain ⟨s,t⟩ := h.actions (by omega : k<n)
  dsimp only
  rw [(h.actions (by omega : k+1<n)).1,t,s]
  generalize state x j k=z at m low ⊢
  rcases z with ⟨a,b,c,d,e⟩
  dsimp only at m low
  subst a b
  decide +revert +kernel

def Bank.undo (z : Bank) : Bank :=
  let a := !z.mode
  let s := z.address ^^ a
  let x := z.low ^^ !s
  let y := z.high ^^ s
  ⟨a,s,x,y,z.target ^^ (if s then y else x)⟩

theorem undo (z : Bank) : z.undo.instruction=z ∧ z.instruction.undo=z := by
  rcases z with ⟨a,b,c,d,e⟩;decide +revert +kernel

private theorem extend (h : observe x j=observe y j) (o : ∀ i>j, x i=y i) :
    ∀ i≥j-4, x i=y i := by
  intro i hi
  rcases (show i=j ∨ i=j-1 ∨ i=j-2 ∨ i=j-3 ∨ i=j-4 ∨ j<i by omega) with
    rfl|rfl|rfl|rfl|rfl|lt
  · exact congrArg Bank.mode h
  · exact congrArg Bank.address h
  · exact congrArg Bank.low h
  · exact congrArg Bank.high h
  · exact congrArg Bank.target h
  exact o i lt

private theorem equal_observation (h : ∀ i≥j-4, x i=y i) (t : Nat) :
    observe (frame x t) j = observe (frame y t) j := by
  have eq := same h t
  rw [observe,observe,eq _ (by omega),eq _ (by omega),eq _ (by omega),
    eq _ (by omega),eq _ (by omega)]

/-- The remaining 3,625 ticks of a cycle use the current bank contents,
even for an independently chosen replacement of all five output bits. -/
theorem finish (h : Window x j 1) (tail : ∀ i>j, y i=frame x 80 i) :
    observe (frame y 3625) j = (observe y j).undo.cycle := by
  let w := set x j (observe y j).undo
  have right : ∀ i>j, w i=x i := fun i hi => outside _ _ _ _ (.inr hi)
  have power : Powered w j 3705 := h.copy right
  have gate := (power.shrink (show 80≤3705 by decide)).instruction
  have v : observe w j = (observe y j).undo := set_here _ _ _
  rw [v,(undo _).1] at gate
  have all := extend gate (fun i hi =>
    (same (a:=j+1) (x:=w) (y:=x) (fun q hq => right q (by omega))
      80 i (by omega)).trans (tail i hi).symm)
  rw [← equal_observation all,← add,show 80+3625=3705 by rfl,power.cycle,v]

/-- A single change at the written low bit changes the next high bit.
The next address and the old high bit are identical in both runs. -/
theorem diagnostic (h : Window x j 1) (mode : x j=false) (addr : x (j-1)=false) :
    let u := frame x 80
    let y : Row := fun k => if k=j-2 then !(u k) else u k
    let c := frame x 3705
    let d := frame y 3625
    c (j-1)=true ∧ d (j-1)=true ∧ c (j-3)≠d (j-3) := by
  let u := frame x 80
  let y : Row := fun k => if k=j-2 then !(u k) else u k
  have f := finish (y:=y) h (fun i hi => if_neg (by omega))
  have g := (show Powered x j 3705 from h).cycle
  have e : observe y j={observe u j with low := !(observe u j).low} := by
    simp [observe,y,show j≠j-2 by omega,show j-1≠j-2 by omega,
      show j-3≠j-2 by omega,show j-4≠j-2 by omega]
  have a : observe u j=(observe x j).instruction :=
    Powered.instruction ((show Powered x j 3705 from h).shrink (by decide))
  rw [e,a] at f
  have claim : (observe (frame x 3705) j).address=true ∧ (observe (frame y 3625) j).address=true ∧
      (observe (frame x 3705) j).high≠(observe (frame y 3625) j).high := by
    rw [g,f,observe,mode,addr]
    generalize x (j-2)=b
    generalize x (j-3)=c
    generalize x (j-4)=d
    cases b <;> cases c <;> cases d <;> decide
  dsimp only [observe] at claim
  exact claim

end Rule30.Rotor
