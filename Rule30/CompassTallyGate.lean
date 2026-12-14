import Rule30.CompassTallyLayout

/-!
The leading pair of ones is the current unary marker of A. Its
distance from the two decision cells decreases by two every tick.
At zero those cells are both high. At every command the old parity
of B is adjacent to the decision and the next tick writes it.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally.Board
open Pulse (Path)
open HeadContact (Train)
open Ruler (frame)

variable (q : Board)

theorem top (a b : Nat) (k : Int) (h : q.r<k) :
    q.row a b k=frame q.e.seed (q.age a) k :=
  Ruler.same (a:=q.r+1) (x:=q.epoch b)
    (fun i u => q.e.armed q.i (rank b) i (show q.r<i by omega)) _ _ (by omega)

theorem marker {a : Nat} (h : a≤q.cap) (b : Nat) :
    Path (q.row a b) q.r (q.pulse a) true := by
  obtain ⟨u,_,g,s,f,_⟩ := q.order h
  have t : q.pulse a+↑(q.age a)=q.e.site-↑(q.age a) := by omega
  refine ⟨by omega,?_,?_,?_⟩
  · rw [q.top _ _ _ (by omega),frame,t]
    exact (q.e.start.after _).1
  · rw [q.top _ _ _ (by omega),frame,show q.pulse a+1+↑(q.age a)=q.e.site-↑(q.age a)+1 by omega]
    exact q.e.second _ u
  intro j l hi
  rw [q.top _ _ _ l,frame]
  exact (q.e.start.after _).2 _ (by omega)

theorem literal {a : Nat} (h : a≤q.cap) (b : Nat) :
    q.row a b q.r=parity b := by
  have g := q.positions
  have z := (q.order h).2.1
  unfold w at g
  have c : ∀ i, q.r<i → i≤q.r+2*↑(q.age a) → q.epoch b i=false := by
    intro i l hi
    exact q.e.clear q.i (rank b) i l (by omega)
  rw [row,Pulse.hold c,epoch,r,q.e.value,rank,stamp,odd_mul,parity]
  exact decide_eq_decide.mpr (by omega)

theorem gate {a : Nat} (h : a≤q.cap) (b : Nat) :
    Path (q.row a b) q.r q.w (flag a) := by
  have p := q.marker h b
  by_cases z : a=0
  · simpa only [pulse,z,flag,Int.natCast_zero,Int.mul_zero,Int.add_zero] using p
  have u : q.w+1<q.pulse a := by unfold pulse;omega
  have s := q.positions
  rw [flag,decide_eq_false z]
  exact ⟨by omega,p.gap _ (by omega) (by omega),p.gap _ (by omega) u,
    fun k l t => p.gap k l (by omega)⟩

/-- The cell two rays above the parity is always the new decision.
The OR feeding the parity update has exactly the same value. -/
theorem wires {a : Nat} (h : a≤q.cap) (b : Nat) :
    let x := q.row a b
    x (q.r+2)=flag a ∧ (x (q.r+1) || x (q.r+2))=flag a := by
  have f := q.gate h b
  dsimp only
  rcases q.positions with p|p
  · rw [show q.r+2=q.w+1 by omega,←p,f.first,f.second,Bool.or_self]
    exact ⟨rfl,rfl⟩
  rw [←p,f.gap (q.r+1) (by omega) (by omega),f.first,Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem write {a : Nat} (h : a≤q.cap) (b : Nat) :
    frame (q.row a b) 1 q.r=(q.row a b q.r ^^ q.row a b (q.r+2)) := by
  rw [Pulse.update,Ruler.origin,(q.wires h b).2,(q.wires h b).1]

theorem written {a : Nat} (h : a≤q.cap) (b : Nat) :
    frame (q.row a b) 1 q.r=parity (nextB a b) := by
  rw [q.write h,q.literal h,(q.wires h b).1,(bump ..).2]

theorem consume {a : Nat} (h : a≤q.cap) (b : Nat) :
    let x := q.row a b
    let y := frame x (q.cost a b)
    y q.r=frame x 1 q.r ∧ y (q.r+2)=flag (q.nextA a) ∧
      frame y 1 q.r=(frame x 1 q.r ^^ y (q.r+2)) := by
  dsimp only
  rw [q.step h,q.write (q.bound h),q.literal (q.bound h),q.written h,(q.wires (q.bound h) _).1]
  exact ⟨rfl,rfl,rfl⟩

theorem operation {a : Nat} (h : a≤q.cap) (b n : Nat) :
    let x := frame (q.row a b) (q.elapsed a b n)
    let s := iterateSource q.next (a,b) n
    let y := frame x (q.cost s.1 s.2)
    x q.w=flag s.1 ∧ x (q.w+1)=flag s.1 ∧ x q.r=parity s.2 ∧
      x (q.r+2)=flag s.1 ∧ frame x 1 q.r=(x q.r ^^ x (q.r+2)) ∧
      y q.r=frame x 1 q.r ∧ y (q.r+2)=flag (q.nextA s.1) ∧
      frame y 1 q.r=(frame x 1 q.r ^^ y (q.r+2)) := by
  obtain ⟨_,u,v⟩ := q.simulation h b n
  dsimp only
  rw [v]
  exact ⟨(q.gate u _).first,(q.gate u _).second,q.literal u _,(q.wires u _).1,
    q.write u _,q.consume u _⟩

end Rule30.Rotor.Front.Pair.Compass.Tally.Board
