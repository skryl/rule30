import Rule30.PentaTollEastStrikeGridFifoPath

/-! The stationary FIFO's physical heartbeat and a finite detector
for the first missing beat. A singleton zero is really stored, read
and removed before the empty queue becomes permanent. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def pickup (x : Row) (k : Nat) := run x (524288*k+69108) 168
def held (x : Row) : Nat → StrikePort.Digit
  | 0 => 3
  | k+1 => advance (held x k) (pickup x k)
def queue (x : Row) (k : Nat) := contents (held x k)
def healthy (x : Row) (n : Nat) := ∀j,j<n → pickup x (2*j+1)=false
def release (x : Row) (n : Nat) := queue x (2*n+1)=[true] ∧ pickup x (2*n+1)=true

theorem law (x : Row) (k : Nat) :
    queue x (k+1)=step (queue x k) (pickup x k) := (action _ _).1

theorem next (x : Row) (n : Nat) :
    healthy x (n+1) ↔ healthy x n ∧ pickup x (2*n+1)=false := by
  constructor
  · intro h
    exact ⟨fun j l => h j (by omega),h n (by omega)⟩
  rintro ⟨g,h⟩ j l
  by_cases d : j=n
  · subst j;exact h
  exact g j (by omega)

theorem even (x : Row) (n : Nat) :
    held x (2*n)≠1 ∧ (held x (2*n)=3 ↔ healthy x n) := by
  have check : ∀i a b,i≠1 → advance (advance i a) b≠1 ∧
      (advance (advance i a) b=3 ↔ i=3 ∧ b=false) := by decide +kernel
  induction n with
  | zero => simp [held,healthy]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,held,held,next,←ih.2]
    exact check _ _ _ ih.1

theorem odd (x : Row) (n : Nat) :
    held x (2*n+1)=if held x (2*n)=3 then 1 else 2 := by
  have check : ∀i b,i≠1 → advance i b=if i=3 then 1 else 2 := by decide +kernel
  rw [held]
  exact check _ _ (even x n).1

theorem waiting (x : Row) (n : Nat) : queue x (2*n+1)=[true] ↔ healthy x n := by
  rw [queue,odd,←(even x n).2]
  split
  · rename_i h
    exact iff_of_true rfl h
  rename_i h
  exact iff_of_false (by decide) h

theorem full (x : Row) (k : Nat) :
    beat (held x k)=true ↔ ∃n,k=2*n ∧ healthy x n := by
  rw [beat,decide_eq_true_eq]
  constructor
  · intro g
    by_cases p : k%2=0
    · have e : k=2*(k/2) := by omega
      exact ⟨k/2,e,(even _ _).2.mp (by rw [←e];exact g)⟩
    rw [show k=2*(k/2)+1 by omega,odd] at g
    split at g <;> contradiction
  rintro ⟨n,rfl,h⟩
  exact (even _ _).2.mpr h

theorem released (x : Row) (n : Nat) :
    release x n ↔ healthy x n ∧ pickup x (2*n+1)=true := by
  rw [release,waiting]

theorem drained (x : Row) {n : Nat} (g : release x n) :
    queue x (2*n+2)=[false] ∧ ∀k,2*n+3≤k → queue x k=[] := by
  have d : queue x (2*n+2)=[false] := by
    rw [law,g.1,g.2]
    rfl
  refine ⟨d,?_⟩
  intro k l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  induction v with
  | zero => rw [Nat.add_zero,law,d];rfl
  | succ v ih => rw [←Nat.add_assoc,law,ih (by omega)];rfl

theorem live (x : Row) (h : ¬∃n,release x n) (n : Nat) : healthy x n := by
  induction n with
  | zero => simp [healthy]
  | succ n ih =>
    refine (next _ _).mpr ⟨ih,?_⟩
    cases p : pickup x (2*n+1)
    · rfl
    exact False.elim (h ⟨n,(released _ _).mpr ⟨ih,p⟩⟩)

theorem termination (x : Row) : (∃k,queue x k=[]) ↔ ∃n,release x n := by
  constructor
  · rintro ⟨k,q⟩
    apply Classical.byContradiction
    intro h
    have w := live x h (k/2)
    by_cases d : k%2=0
    · rw [queue,show k=2*(k/2) by omega,(even _ _).2.mpr w] at q
      exact (by decide : contents 3≠[]) q
    rw [show k=2*(k/2)+1 by omega,(waiting _ _).mpr w] at q
    contradiction
  rintro ⟨n,g⟩
  exact ⟨_,(drained x g).2 _ (Nat.le_refl _)⟩

def controller : Controller Unit := ⟨fun _ => load,fun _ {_ _ _} h => loadPins h⟩
def program (_ : Nat) := ()
def supply := controller.supply program
def install := controller.install program 0 1 (StrikePort.state 3)
variable {x : Row}

theorem runs (h : Held x (supply 0) (StrikePort.state 3)) (k : Nat) :
    Held (run x (524288*k)) (supply k) (StrikePort.state (held x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,held,pickup,run_add,run_add]
    exact (cycle (i:=held x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled program k),ih.data⟩).2.2.2

theorem built (u : List Bool) : install.row u=controller.row program (StrikePort.state 3) u :=
  controller.built (p:=program) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun k => (runs (controller.seed program (StrikePort.state 3) []) k).base) u

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (u : List Bool) : Held (install.row u) (supply 0) (StrikePort.state 3) := by
  rw [built]
  exact controller.seed program (StrikePort.state 3) u

/-- A literal head at site 5. The empty word has code 01 in the
order 5,4. A drained zero has code 00. A pair has code 11. -/
theorem registers (u : List Bool) (k : Nat) :
    let x := install.row u
    let y := run x (524288*k)
    y 5=(queue x k).headD false ∧ (y 5 && y 4)=beat (held x k) ∧
    (y 5=false ∧ y 4=true ↔ queue x k=[]) := by
  dsimp only
  have r := runs (seed u) k
  have h : run (install.row u) (524288*k) 5=(StrikePort.code (held (install.row u) k)).testBit 5 :=
    (r.data 5 (by decide)).symm
  have b : run (install.row u) (524288*k) 4=(StrikePort.code (held (install.row u) k)).testBit 4 :=
    (r.data 4 (by decide)).symm
  rw [h,b]
  exact observe _

theorem readings (u : List Bool) (k : Nat) :
    let x := install.row u
    run x (524288*k+69556) (-8)=beat (held x k) ∧
    Window (run x (524288*k+69537)) (beat (held x k)) ∧
    run x (524288*k+71001) (-881)=(!beat (held x k)) := by
  dsimp only
  have r := runs (seed u) k
  have s := cycle (i:=held (install.row u) k) (x:=run (install.row u) (524288*k))
    (y:=supply (k+1)) ⟨r.base.trans (controller.assembled program k),r.data⟩
  rw [run_add,run_add,run_add]
  exact ⟨s.1,s.2.1,s.2.2.1⟩

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => beat (held (install.row u) k)) :=
  fun k => (readings u k).2.1

/-- Exact all-tick law. Each physical pair 11 starts one heartbeat. -/
theorem pulse (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃n,t=1048576*n+70515 ∧ healthy (install.row u) n := by
  rw [Window.equivalent (profile u),Window.allTicks (profile u)]
  constructor
  · rintro ⟨k,d,p⟩
    obtain ⟨n,l,h⟩ := (full _ _).mp p
    exact ⟨n,by omega,h⟩
  rintro ⟨n,d,h⟩
  exact ⟨2*n,by omega,(full _ _).mpr ⟨n,rfl,h⟩⟩

theorem running (u : List Bool) (h : ¬∃k,queue (install.row u) k=[]) (t : Nat) :
    single (install.row u) t ↔ ∃n,t=1048576*n+70515 := by
  rw [pulse]
  exact ⟨fun ⟨n,d,_⟩ => ⟨n,d⟩,fun ⟨n,d⟩ => ⟨n,d,live _ (fun g => h ((termination _).mpr g)) n⟩⟩

/-- Two words at one site and one expected low replaced by a high.
The reference pulse fixes the phase without any clock input. -/
def missed (x : Row) (t : Nat) :=
  single x t ∧ run x (t+1048576+486) (-881)=true

theorem missed_iff (u : List Bool) (t : Nat) :
    missed (install.row u) t ↔ ∃n,t=1048576*n+70515 ∧ release (install.row u) n := by
  have bit (n : Nat) (d : t=1048576*n+70515) :
      run (install.row u) (t+1048576+486) (-881)=true ↔ ¬healthy (install.row u) (n+1) := by
    rw [show t+1048576+486=524288*(2*(n+1))+71001 by omega,
      (readings u _).2.2,←(even _ _).2,beat]
    simp
  rw [missed,pulse]
  constructor
  · rintro ⟨⟨n,d,h⟩,m⟩
    have z := (bit _ d).mp m
    refine ⟨n,d,(released _ _).mpr ⟨h,?_⟩⟩
    cases b : pickup (install.row u) (2*n+1)
    · exact False.elim (z ((next _ _).mpr ⟨h,b⟩))
    rfl
  rintro ⟨n,d,r⟩
  obtain ⟨h,b⟩ := (released _ _).mp r
  refine ⟨⟨n,d,h⟩,(bit _ d).mpr ?_⟩
  intro v
  have e := ((next _ _).mp v).2
  rw [b] at e
  exact (by decide : true≠false) e

theorem detectsEmpty (u : List Bool) :
    (∃t,missed (install.row u) t) ↔ ∃k,queue (install.row u) k=[] := by
  rw [termination]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨n,_,g⟩ := (missed_iff _ _).mp m
    exact ⟨n,g⟩
  rintro ⟨n,g⟩
  exact ⟨_,(missed_iff _ _).mpr ⟨n,rfl,g⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo
