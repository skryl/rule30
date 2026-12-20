import Rule30.GridRevisitClockRailCounterRestart

/-!
A shorter synchronization bound for the west. Each stage of the
inverse clock discards an initial interval long enough for every
incoming carry to agree. The 120 successive intervals fit in a
single 713-cell word. The table packs the 121 endpoints in 10-bit
fields. This bound only determines a static distance for the receiver.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart.Sync
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
open Counter (sameCarry)

def endpoints : Nat := 0x2c9b0aaeaaaa6a8a9ea6a96a4a8da22809f2799d2709b6689926196a5694e4e92a4790a3e8ee2e8921d82605805fd7e5f27b9eb799e277dda759d3731ba6cd9f66d9764d8f629855f5795d9715b56a599625795a559525394a519424f93a4d9324b9294911c461154410c42505404fd3e4f53c4ed368d32c0a925491234892147e1e8771c06c1a4651845d164551444d124450f82a08c00
def edge (i : Nat) := (endpoints >>> (10*i))%1024
def delta (i : Nat) := edge (i+1)-edge i
def port (i : Nat) := drop (Lock.phase i) (edge i)

set_option maxHeartbeats 28000000 in
theorem table : ∀i : Fin 120,
    edge i.val≤edge (i.val+1) ∧ edge (i.val+1)≤713 ∧
    ∀q : Fin 3,carry (Counter.trit q) (port i.val) (delta i.val)=
      carry cold (port i.val) (delta i.val) := by decide +kernel

theorem joins (i : Nat) (h : i<120) (a b : Carry) :
    carry a (port i) (delta i)=carry b (port i) (delta i) := by
  have e (q : Carry) : carry q (port i) (delta i)=carry cold (port i) (delta i) := by
    cases q
    · rfl
    · exact (table ⟨i,h⟩).2.2 1
    · exact (table ⟨i,h⟩).2.2 2
  exact (e a).trans (e b).symm

variable {x y : Tape} {i n m : Nat}

theorem exchange (h : i<120) (u : drop x n=port i) (v : drop y m=port i) :
    drop (scan x) (n+delta i)=drop (scan y) (m+delta i) := by
  rw [handover,handover,along,along,u,v,joins i h (state x n) (state y m),
    Rec.split,Rec.split y,u,v]

theorem cyclic (i : Nat) : drop (Lock.phase i) 713=Lock.phase i := by
  funext j
  simp only [Lock.phase,Stage.periodic,drop,show (713+j)%713=j%713 by omega]

theorem undo (h : i<120) (e : drop x (n+edge i)=port i) :
    drop (scan x) (n+edge (i+1))=port (i+1) := by
  have z : drop (Lock.phase i) (713+edge i)=port i := by rw [Rec.split,cyclic]; rfl
  have j := exchange h e z
  have a : edge i+delta i=edge (i+1) := Nat.add_sub_of_le (table ⟨i,h⟩).1
  rw [Nat.add_assoc,Nat.add_assoc 713,a,Rec.split (scan (Lock.phase i)) 713] at j
  have v := Lock.advance (x:=Lock.phase i) (n:=0) (i:=i)
    (by funext j; simp [drop])
  rw [v] at j
  exact j

theorem lap (h : drop x n=Race.tail) (i : Nat) (u : i≤120) :
    drop (passes x i) (n+edge i)=port i := by
  induction i with
  | zero =>
    rw [show edge 0=0 by decide,Nat.add_zero,passes,h,port,show edge 0=0 by decide]
    funext j
    rw [drop,Nat.zero_add];rfl
  | succ i ih => rw [passes]; exact undo u (ih (by omega))

theorem full (h : drop x n=Race.tail) : drop (passes x 120) (n+713)=Race.tail := by
  have a := lap h 120 (by decide)
  rw [port,show edge 120=713 by decide,cyclic] at a
  exact a

theorem initial (h : drop x n=Race.tail) (k : Nat) :
    drop (passes x (120*k)) (n+713*k)=Race.tail := by
  induction k with
  | zero => simpa [passes]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,passes_add,←Nat.add_assoc]
    exact full ih

theorem inside (h : drop x n=Race.tail) (i : Nat) (u : i<120) :
    drop (passes x i) (n+713)=Lock.phase i := by
  have a := lap h i (by omega)
  have l : edge i≤713 := Nat.le_trans (table ⟨i,u⟩).1 (table ⟨i,u⟩).2.1
  have r : edge i+(713-edge i)=713 := Nat.add_sub_of_le l
  rw [←r,←Nat.add_assoc,Rec.split,a,port,←Rec.split,r,cyclic]

theorem recover (h : drop (steps x i) n=Race.tail) :
    drop x (n+713*((i+119)/120))=Lock.phase i := by
  have a := initial h (i/120)
  by_cases u : i%120=0
  · rw [show 120*(i/120)=i by omega,reverse_cancel,
      show (i/120)=(i+119)/120 by omega] at a
    rw [Lock.phase,Lock.bits,show i%15=0 by omega,if_pos rfl]
    exact a
  have b := inside a (i%120) (by omega)
  rw [←passes_add,show 120*(i/120)+i%120=i by omega,reverse_cancel,Nat.add_assoc,
    show 713*(i/120)+713=713*((i+119)/120) by omega] at b
  rw [b,Lock.phase,Lock.phase,Lock.bits,Lock.bits,show i%120%15=i%15 by omega]

end Rule30.Grid.Revisit.ClockRail.Machine.Restart.Sync
