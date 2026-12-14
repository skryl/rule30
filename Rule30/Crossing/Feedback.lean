import Rule30.Crossing.Bank

/-!
A three-phase feedback cycle, reached from two independent input
cells. Every phase writes two cells. Phase c reads the low cell
as another command and writes again on the same rays. Each passage
through c restores the complete bank for another pair of writes.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

def stride (x : Row) (k : Nat) := atSite (front x (36*k)) (-52*k)
def phase : Phase → Nat → Phase
  | q, 0 => q
  | q, k+1 => (phase q k).next

def gap (q : Phase) := match q with
  | .a => 3
  | .b => 2
  | .c => 1

theorem stride_zero (x : Row) : stride x 0 = x := by
  funext i;simp [stride,atSite,front,run]

theorem stride_step (x : Row) (k : Nat) :
    stride x (k+1) = block.turn (stride x k) := by
  rw [stride,turn_eq,stride,local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x (36*(k+1)) (-52*↑(k+1)+i) =
    front x (36*k+36) (-52*↑k+(-(52:Int)+i))
  rw [show 36*(k+1)=36*k+36 by omega]
  congr 1;omega

theorem stride_add (x : Row) (m n : Nat) :
    stride x (m+n) = stride (stride x m) n := by
  rw [stride,stride,stride,local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite,Nat.mul_add]
  congr 1;omega

theorem stride_launch (x : Row) (k : Nat) :
    stride (launch x) k = atSite (front x (32+36*k)) (-46-52*k) := by
  rw [stride,launch_eq,local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  congr 1;omega

theorem stride_write (x : Row) (k : Nat) :
    write (stride (launch x) k) = stride x (k+1) := by
  rw [write_eq,stride_launch,local_eq,← combine,stride,
    show 32+36*k+4=36*(k+1) by omega]
  funext i
  rw [atSite,atSite,atSite]
  congr 1;omega

theorem stride_after (x : Row) (k : Nat) :
    stride (after x) k = atSite (front x (27+36*k)) (-46-52*k) := by
  rw [stride,after,local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  congr 1;omega

theorem phase_three (q : Phase) (k : Nat) : phase q (k+3) = phase q k := by
  simp only [phase]
  cases phase q k <;> rfl

theorem phase_return (q : Phase) (k : Nat) : phase q (3*k) = q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 3*(k+1)=3*k+3 by omega,phase_three,ih]

theorem phase_write (q : Phase) (m : Nat) :
    phase q (3*m+(gap q-1)) = .c := by
  cases q <;> simp [gap,phase,phase_return,Phase.next]

variable {x : Row} {q : Phase} {u v : Bool}

theorem Ready.all (h : Ready x q) (k : Nat) : Ready (stride x k) (phase q k) := by
  induction k with
  | zero => rw [stride_zero];exact h
  | succ k ih => rw [stride_step];exact ih.next

/-- A raw pair is written after a delay determined by the marker.
The next opportunity is three rounds later, on the very same run. -/
theorem Ready.bank (h : Ready x q) (k : Nat) :
    Recorded (Cycle.write (stride x (3*k+(gap q-1)))) true false := by
  have p := h.all (3*k+(gap q-1))
  rw [phase_write] at p
  exact record p

theorem Recorded.all (h : Recorded x u v) (k : Nat) :
    Ready (stride (launch x) k) (phase (action u v) k) := h.next.all k

theorem Recorded.back (h : Recorded x u v) (m : Nat) :
    Recorded (stride x (gap (action u v)+3*m)) true false := by
  have p := h.next.bank m
  rw [stride_write,show 3*m+(gap (action u v)-1)+1=gap (action u v)+3*m by
    cases action u v <;> simp [gap] <;> omega] at p
  exact p

theorem wait (u v : Bool) :
    gap (action u v) = 2 + u.toNat - v.toNat := by
  cases u <;> cases v <;> decide

theorem restored (u v : Bool) (m : Nat) :
    Recorded (stride (seed u v) (2+u.toNat-v.toNat+3*m)) true false := by
  rw [← wait]
  exact (initialized u v).back m

theorem observed (x : Row) (h : Recorded x u v) (m : Nat) :
    let t := 32+108*m
    let j := -14-48*(m:Int)
    run x t j = (!u && v) ∧ run x t (j+4) = (u && !v) := by
  have p := h.all (3*m)
  rw [phase_return,stride_launch] at p
  obtain ⟨a,b⟩ := p.2.data
  rw [atSite,front] at a b
  have c : (action u v).low = (!u && v) ∧ (action u v).high = (u && !v) := by
    cases u <;> cases v <;> decide
  rw [c.1,show 32+36*(3*m)=32+108*m by omega,
      show -46-52*↑(3*m)+0+↑(32+108*m)= -14-48*(m:Int) by omega] at a
  rw [c.2,show 32+36*(3*m)=32+108*m by omega,
      show -46-52*↑(3*m)+4+↑(32+108*m)= -14-48*(m:Int)+4 by omega] at b
  exact ⟨a,b⟩

/-- Change either or both cells at the second write. Coordinates
0 and 4 here are physically at 5 and 9 on the preceding run. -/
theorem third (h : Recorded x u v) (b e : Bool) (m : Nat) :
    let y := change (front x 5) b e
    let t := 27+108*m
    let j := -19-48*(m:Int)
    run y t j = (!u && v) ∧ run y t (j+4) = (u && !v && b) := by
  have p := (h.again b e).all (3*m)
  rw [phase_return,stride_after] at p
  obtain ⟨a,c⟩ := p.2.data
  rw [atSite,front] at a c
  rw [(gates u v b).1,show 27+36*(3*m)=27+108*m by omega,
    show -46-52*↑(3*m)+0+↑(27+108*m)= -19-48*(m:Int) by omega] at a
  rw [(gates u v b).2,show 27+36*(3*m)=27+108*m by omega,
    show -46-52*↑(3*m)+4+↑(27+108*m)= -19-48*(m:Int)+4 by omega] at c
  exact ⟨a,c⟩

/-- One autonomous orbit. The pair is restored on every listed visit.
The low bit is reused as the mode of a succeeding gate. -/
theorem repeated (u v : Bool) (m : Nat) :
    let k := 2+u.toNat-v.toNat+3*m
    let x := stride (seed u v) k
    x 0 = true ∧ x 4 = false ∧
    Has (front x 1) 0 11 (join 1 6 28 22) ∧
    front x 5 0 = true ∧ front x 5 4 = false := by
  have h := restored u v m
  exact ⟨h.cells.1,h.cells.2.1,h.command,h.cells.2.2⟩

/-- A diagnostic can be repeated at *any* return. The first write is
sampled again on the same rays, with a second controlled change at
the fifth tick. The complete interface then holds once more. -/
theorem respond (u v : Bool) (m : Nat) (a c b e : Bool) (n : Nat) :
    let i := 2+u.toNat-v.toNat+3*m
    let x := change (stride (seed u v) i) a c
    let y := change (front x 5) b e
    x 0 = a ∧ x 4 = c ∧ front x 5 0 = (a ^^ c) ∧ front x 5 4 = c ∧
    Ready (stride (after y) (3*n)) (result a c b) ∧
    Recorded (write (stride (after y) (3*n+(gap (result a c b)-1)))) true false := by
  have h := (restored u v m).rewrite a c
  have p := h.again b e
  have q := p.all (3*n)
  rw [phase_return] at q
  exact ⟨h.cells.1,h.cells.2.1,h.cells.2.2.1,h.cells.2.2.2,q,p.bank n⟩

end Rule30.PhaseReader.Memory.Route.Cycle
